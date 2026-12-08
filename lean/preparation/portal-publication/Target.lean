import Mathlib

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

abbrev GirardGourBipartiteMatrix (a b : ℕ) :=
  Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ

abbrev GirardGourTwoQubitMatrix := GirardGourBipartiteMatrix 2 2

def girardGourPartialTransposeB (σ : GirardGourTwoQubitMatrix) :
    GirardGourTwoQubitMatrix :=
  fun (i, j) (k, l) => σ (i, l) (k, j)

/-- Equation (1) of Girard–Gour, with negative parts taken as positive matrices. -/
noncomputable def girardGourBinegativity (σ : GirardGourTwoQubitMatrix) : ℝ :=
  ((girardGourPartialTransposeB σ)⁻).trace.re +
    2 * ((girardGourPartialTransposeB ((girardGourPartialTransposeB σ)⁻))⁻).trace.re

/-- Evaluate a finite LOCC tree on an unnormalized input. A local step may change
its actor's dimension. At a leaf both systems are qubits, and leaves with the
same reported classical label contribute to the same output matrix. -/
inductive GirardGourFiniteLOCC (n : ℕ) :
    {a b : ℕ} → GirardGourBipartiteMatrix a b →
      (Fin n → GirardGourTwoQubitMatrix) → Prop
  | output (label : Fin n) (σ : GirardGourTwoQubitMatrix) :
      GirardGourFiniteLOCC n σ (fun k => if k = label then σ else 0)
  | alice {a b m : ℕ} {dim : Fin m → ℕ}
      (A : (i : Fin m) → Matrix (Fin (dim i)) (Fin a) ℂ)
      (complete : (∑ i, (A i)ᴴ * A i) = 1)
      {σ : GirardGourBipartiteMatrix a b}
      {outputs : Fin m → Fin n → GirardGourTwoQubitMatrix}
      (next : ∀ i, GirardGourFiniteLOCC n
        ((A i ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ)) * σ *
          (A i ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ))ᴴ) (outputs i)) :
      GirardGourFiniteLOCC n σ (fun k => ∑ i, outputs i k)
  | bob {a b m : ℕ} {dim : Fin m → ℕ}
      (B : (i : Fin m) → Matrix (Fin (dim i)) (Fin b) ℂ)
      (complete : (∑ i, (B i)ᴴ * B i) = 1)
      {σ : GirardGourBipartiteMatrix a b}
      {outputs : Fin m → Fin n → GirardGourTwoQubitMatrix}
      (next : ∀ i, GirardGourFiniteLOCC n
        (((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ B i) * σ *
          ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ B i)ᴴ) (outputs i)) :
      GirardGourFiniteLOCC n σ (fun k => ∑ i, outputs i k)

/-- The probability-weighted binegativity of one reported output. -/
noncomputable def girardGourWeightedBinegativity
    (τ : GirardGourTwoQubitMatrix) : ℝ :=
  let p := τ.trace.re
  if 0 < p then p * girardGourBinegativity (((p⁻¹ : ℝ) : ℂ) • τ) else 0

/-- The average monotonicity question for finite-round LOCC on two qubits. -/
def wishpool_target_prop : Prop :=
  ∀ (σ : GirardGourTwoQubitMatrix), (σ.PosSemidef ∧ σ.trace = 1) →
    ∀ (n : ℕ) (outputs : Fin n → GirardGourTwoQubitMatrix),
      GirardGourFiniteLOCC n σ outputs →
        (∑ k, girardGourWeightedBinegativity (outputs k)) ≤ girardGourBinegativity σ

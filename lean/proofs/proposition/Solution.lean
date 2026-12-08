-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Quantum.Entanglement.TwoQubitBinegativityMonotonicityRefutation

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

private theorem trace_complete_family {ι : Type} [Fintype ι]
    {r : ι → Type} [∀ i, Fintype (r i)] {s : Type} [Fintype s] [DecidableEq s]
    (K : (i : ι) → Matrix (r i) s ℂ) (σ : Matrix s s ℂ)
    (complete : (∑ i, (K i)ᴴ * K i) = 1) :
    (∑ i, (K i * σ * (K i)ᴴ).trace) = σ.trace := by
  calc
    _ = ∑ i, ((K i)ᴴ * K i * σ).trace :=
      Finset.sum_congr rfl (fun i _ => Matrix.trace_mul_cycle (K i) σ (K i)ᴴ)
    _ = σ.trace := by rw [← Matrix.trace_sum, ← Finset.sum_mul, complete, one_mul]

private theorem finiteLOCC_trace {a b n : ℕ} {σ : GirardGourBipartiteMatrix a b}
    {outputs : Fin n → GirardGourTwoQubitMatrix}
    (protocol : GirardGourFiniteLOCC n σ outputs) :
    (∑ k, (outputs k).trace) = σ.trace := by
  have sum_comm_trace (m : ℕ) (out : Fin m → Fin n → GirardGourTwoQubitMatrix) :
      (∑ k, (∑ i, out i k).trace) = ∑ i, ∑ k, (out i k).trace := by
    simp_rw [Matrix.trace_sum]
    exact Finset.sum_comm
  induction protocol with
  | output label state =>
    simp [Matrix.trace_zero, apply_ite]
  | @alice a b m dim A complete state out _ ih =>
    rw [sum_comm_trace]
    simp_rw [ih]
    apply trace_complete_family
    calc
      _ = ∑ i, ((A i)ᴴ * A i) ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ) := by
        simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, one_mul]
      _ = (∑ i, (A i)ᴴ * A i) ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ) := by
        ext ⟨x, y⟩ ⟨z, w⟩
        simp [Matrix.sum_apply, Finset.sum_mul]
      _ = 1 := by rw [complete, Matrix.one_kronecker_one]
  | @bob a b m dim B complete state out _ ih =>
    rw [sum_comm_trace]
    simp_rw [ih]
    apply trace_complete_family
    calc
      _ = ∑ i, (1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ ((B i)ᴴ * B i) := by
        simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, one_mul]
      _ = (1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ (∑ i, (B i)ᴴ * B i) := by
        ext ⟨x, y⟩ ⟨z, w⟩
        simp [Matrix.sum_apply, Finset.mul_sum]
      _ = 1 := by rw [complete, Matrix.one_kronecker_one]

private theorem oneWay_as_single_outcome
    (E : GirardGourTwoQubitMatrix → GirardGourTwoQubitMatrix)
    (hE : D5.S3.Quantum.Entanglement.TwoQubitBinegativityMonotonicityRefutation.IsOneWayLOCC E)
    (σ : GirardGourTwoQubitMatrix) :
    GirardGourFiniteLOCC 1 σ (fun _ => E σ) := by
  obtain ⟨n, m, A, B, hA, hB, hE⟩ := hE
  let I : Matrix (Fin 2) (Fin 2) ℂ := 1
  let branch (i : Fin n) (j : Fin (m i)) :=
    (I ⊗ₖ B i j) * ((A i ⊗ₖ I) * σ * (A i ⊗ₖ I)ᴴ) * (I ⊗ₖ B i j)ᴴ
  have protocols (i : Fin n) : GirardGourFiniteLOCC 1
      ((A i ⊗ₖ I) * σ * (A i ⊗ₖ I)ᴴ) (fun _ => ∑ j, branch i j) := by
    refine GirardGourFiniteLOCC.bob (dim := fun _ => 2) (B i) (hB i)
      (outputs := fun j _ => branch i j) ?_
    intro j
    have label (k : Fin 1) : k = 0 := Subsingleton.elim _ _
    simpa [label] using GirardGourFiniteLOCC.output (0 : Fin 1) (branch i j)
  have protocol := GirardGourFiniteLOCC.alice
    (dim := fun _ => 2) A hA protocols
  have action : ∀ i j, branch i j = (A i ⊗ₖ B i j) * σ * (A i ⊗ₖ B i j)ᴴ := by
    intro i j
    have compose : (I ⊗ₖ B i j) * (A i ⊗ₖ I) = A i ⊗ₖ B i j := by
      rw [← Matrix.mul_kronecker_mul]
      simp [I]
    rw [← compose]
    simp only [branch, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simpa only [hE σ, action] using protocol

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro average
  apply D5.S3.Quantum.Entanglement.TwoQubitBinegativityMonotonicityRefutation.result
  intro σ hσ E hE
  have protocol := oneWay_as_single_outcome E hE σ
  have traceE : (E σ).trace = 1 := by
    simpa using (finiteLOCC_trace protocol).trans hσ.2
  have averageE := average σ hσ 1 (fun _ => E σ) protocol
  change girardGourBinegativity (E σ) ≤ girardGourBinegativity σ
  simpa [girardGourWeightedBinegativity, traceE] using averageE

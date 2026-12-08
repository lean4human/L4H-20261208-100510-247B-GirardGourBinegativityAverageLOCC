# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is two-qubit binegativity a full entanglement monotone under finite-round LOCC?

## Original statement

    For a two-qubit density matrix $\sigma$, let $\Gamma$ denote partial transpose on Bob's qubit. For Hermitian $X$, let $X_-$ be the positive semidefinite negative part, with $X=X_+-X_-$. The binegativity in Eq. (1) is
    $$
    N_2(\sigma)=\operatorname{Tr}\big[(\sigma^\Gamma)_-\big]
    +2\operatorname{Tr}\big[\big(((\sigma^\Gamma)_-)^\Gamma\big)_-\big].
    $$
    
    Apply a finite-round protocol of local operations and classical communication (LOCC) to $\sigma$. Let $k$ range over its finite set of reported classical outcomes. Sum the unnormalized terminal states that have label $k$ to obtain $\tau_k$, and put $p_k=\operatorname{Tr}(\tau_k)$. When $p_k>0$, the conditional two-qubit state is $\sigma_k=\tau_k/p_k$. Does every such protocol and input satisfy
    $$
    \sum_{k:\,p_k>0} p_k N_2(\sigma_k)\le N_2(\sigma)?
    $$

## Source or original work

    Mark W. Girard and Gilad Gour, The binegativity of two qubits, arXiv:1701.02724v3 (2017). Conclusion, p. 4, paragraph #p17.1, “whether it is a full entanglement monotone (i.e., if it is non-increasing on average for LOCC)”.

## Definitions and assumptions

    The input is positive semidefinite with trace one. Each node applies a complete local instrument with finitely many Kraus operators, and the choice of subsequent operations may depend on the classical history. Local intermediate systems may have arbitrary finite dimensions. Every terminal quantum output consists of two qubits. The reported outcome weights satisfy $p_k\ge 0$ and $\sum_k p_k=1$. A zero-probability outcome contributes zero and requires no conditional state. Reporting only a single label gives a deterministic output with probability one.

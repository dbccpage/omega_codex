# PO-020 — Finite Hilbert-Lift Adequacy — Claim Ledger

**Paper Key:** `002_projection_obstruction/020_finite_hilbert_lift_adequacy`  
**Paper Identity:** `PO-020` (`020_finite_hilbert_lift_adequacy.md`, canonical version: `v1.0.0`)  
**Authority Effect:** `None`.  

This ledger provides a claim-by-claim inventory for `PO-020`. It explicitly categorizes definitions, declared theorems, machine-checked statements, imported results, open obligations, and refused upgrades.

---

## 1. Claim-by-Claim Matrix

| ID | Claim | Type | Hypotheses | Proof / Support | Mechanization | Open Obligation / Refusal |
|---|---|---|---|---|---|---|
| **C1** | Terminology discipline distinguishing Hilbert-complex obstruction cohomology from Gromov–Witten quantum cohomology. | DEFINITION | Finite complex vector spaces | §1 | Nomenclature audit | None |
| **C2** | Spectral operator $H_\Omega = \sum_a A_a^\dagger W_a A_a$ ($W_a \succ 0$) prevents sign cancellation: $H_\Omega |\psi\rangle = 0 \iff A_a |\psi\rangle = 0 \ \forall a$. | LEMMA | Positive-definite weights $W_a$ | §2.1 | Matrix eigenvalue test | None |
| **C3** | Finite-Subspace Projection-Obstruction Identity $P A^\dagger A P = (PAP)^\dagger(PAP) + L_P$ with $L_P = P A^\dagger(1-P)AP \succeq 0$. | CORE THEOREM | Orthogonal projector $P = P^\dagger = P^2$ | §3.1 | Matrix identity verification script | None |
| **C4** | Truncation leakage $L_P$ measures exact energy leaked into un-represented subspace $(1-P)\mathcal{H}$; $L_P = 0$ is required for reduced zero validity. | DEFINITION / CRITERIA | Subspace projection $P$ | §3.2 | Matrix leakage spectrum test | Refuses un-bounded Hilbert space reductions without leakage bounds |
| **C5** | Cross-reference linking truncation leakage to Born normalization in `qm_020_born_normalization_and_conditional_hilbert_lift`. | RECOVERY | Conditional Hilbert lift | §4 | Cross-paper link verification | None |
| **C6** | AuthorityEffect status is `None`. All calculations and bounds are diagnostic. | POLICY RULE | None | Front matter & compliance box | Compliance check | None |

---

## 2. Evidence Ceiling and Scope Fences

1. **Evidence Ceiling:** All identity proofs are exact for finite-dimensional complex Hilbert spaces. `AuthorityEffect: None` holds unconditionally.
2. **Scope Fence:** Hilbert lift adequacy applies strictly to declared finite matrix representations. It explicitly refuses any claim to have solved continuum quantum field theory or un-bounded Hamiltonian reductions.

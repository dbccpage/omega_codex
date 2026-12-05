# PO-014 — Finite and Infinite as Observer-Relative Regimes of Obstruction — Claim Ledger

**Paper Key:** `002_projection_obstruction/014_finite_and_infinite_as_observer_relative_regimes_of_obstruction`  
**Paper Identity:** `PO-014` (`014_finite_and_infinite_as_observer_relative_regimes_of_obstruction.md`, canonical version: `v1.0`)  
**Anchor Dependency:** `PO-000` (Zenodo DOI `10.5281/zenodo.21752743`)  
**Authority Effect:** `None`.  

This ledger provides a claim-by-claim inventory for `PO-014`. It explicitly categorizes definitions, declared axioms, prose proofs, machine-checked statements, imported results, open obligations, and refused upgrades.

---

## 1. Claim-by-Claim Matrix

| ID | Claim | Type | Hypotheses | Proof / Support | Mechanization | Open Obligation / Refusal |
|---|---|---|---|---|---|---|
| **A1** | Structure is defined strictly as that which survives successive attempts at quotienting under a declared family of witnesses $\mathcal{W}$. | CORE DEFINITION | Declared witness family $\mathcal{W}$ on cochain space $C^1(K)$ | §2.1, §2.2 | `finite_infinite_witness_quotient_toy.py` | None |
| **A2** | When witnesses resolve successive differences ($\Phi_{\mathcal{W}} > \delta$), surviving structure presents as finite; when differences fall below witness resolution, residual is styled infinite/continuous. | OBSERVER REGIME IDENTIFICATION | Finite resolution floor $\delta_k > 0$ | §2.3, §3.1 | Python test suite `test_finite_infinite_witness_quotient.py` | None |
| **A3** | The continuum is not a completed actual infinity; it is the un-quotientable residual $[\omega_\infty] = \lim_{k \to \infty} [\omega_k] / \ker(\mathcal{W}_k) > 0$. | OPERATIONAL LIMIT THEOREM | Refined sequence of witness families $\mathcal{W}_k$ | §3.1, §3.2 | Python symbolic & numerical limit certificate | Refuses actual infinity & ambient containers |
| **A4** | Postnikov tower stages $X_k$ represent finite-stage approximations; lifting obstructions $[o_k] \in H^{n+1}(X_k; \pi_n)$ block stage-wise section extension. | COHOMOLOGICAL OBSTRUCTION | Fiber sequence $F_k \to X_{k+1} \to X_k$ | §4.1, §4.2 | Python 1-cycle obstruction witness | None |
| **A5** | The Riemann zeta function $\zeta(s)$ zeros can be read as structural loci where prime-stage finite Euler products $P_N(s)$ reach exact arithmetic/analytic residual balance at $\Re(s) = 1/2$. | SPRINGBOARD HYPOTHESIS | Declared prime witness filtration $\mathcal{W}_p$ | §5.1, §5.2 | Python Dirichlet product residual balance script | **Refused:** Does not claim a completed proof of RH in PO-014 |
| **A6** | PO-000 local short-time residual engine $D_e(t) \ge \nu_e t - 24g^2 t^2$ integrates across witness refinement sequences to bound global defect growth. | ANCHOR INTEGRATION | PO-000 product state retractions & RE1--RE5 profile | §1.1, §6 | Python test suite verifying PO-000 bridge invariants | None |
| **A7** | AuthorityEffect status is `None`. All calculations, witness bounds, and obstruction-theoretic lifts are diagnostic. | POLICY RULE | None | Front matter & compliance box | Checked in test suite | None |
| **A8** | Refusal Box: Excludes completed actual infinities, ambient container spaces, singular origins, automatic promotion to RH proof, computational complexity lower bounds, or universal authority. | REFUSED UPGRADES | None | Front matter & §5.2 | Explicitly enforced in ledger & test suite | None |

---

## 2. Evidence Ceiling and Scope Fences

1. **Python Evidence Ceiling:** The executable Python script `code/finite_infinite_witness_quotient_toy.py` and pytest suite `tests/test_finite_infinite_witness_quotient.py` provide exact finite-carrier, finite-instance numerical and symbolic verification. They do not constitute a Lean 4 formal proof of universally quantified prose theorems and operate under `AuthorityEffect: None`.
2. **RH Scope Fence:** The application of witness quotient calculus to $\zeta(s)$ is an operational framing and springboard. It establishes the mathematical language required for an obstruction-theoretic approach to RH, but explicitly refuses any claim to have proved RH within PO-014.

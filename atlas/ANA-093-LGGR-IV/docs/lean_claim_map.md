# Lean Claim Map — LGGR IV

**Paper:** Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction  
**Version:** 0.2.0  
**Date:** 2026-10-15  
**Repair date:** 2026-12-15  
**Default build target:** `LGGR4`  
**Lean version:** `4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release)  
**Build result:** 4 jobs completed successfully  
**Axiom result:** 15 reports; 4 axiom-free; 1 uses only `{propext}`; 10 use only `{Quot.sound, propext}`  
**Source scan:** no `sorry` or `admit` token in any `lean4/*.lean` source  
**Historical census:** `lean4/axiom_report_0.1.1.txt` keeps the 11-report census. The active file is `lean4/axiom_report.txt`.

## Declaration Ledger

| Ledger ID | Declaration | Source | Status | Description |
|---|---|---|---|---|
| `M1` | `LggrIV.finite_notFinDesc_iff_collisions` | `lean4/core.lean` | `MECHANIZED` | Finite complete state list: descent failure iff a collision at every stage, using one default output |
| `M1` | `LggrIV.not_FinDesc_iff` | `lean4/core.lean` | `MECHANIZED` | Failure of finite descent iff non-factorization at every stage |
| `M1` | `LggrIV.stage_collision_witness` | `lean4/core.lean` | `MECHANIZED` | A collision blocks stage factorization |
| `M2` | `LggrIV.finite_chain_limit_nonempty` | `lean4/core.lean` | `MECHANIZED` | Finite chain: one top element pulls back to a nonempty compatible thread |
| `M3` | `LggrIV.finite_stage_identity` | `lean4/core.lean` | `MECHANIZED` | Exact arithmetic identity $3x_n + 1 = (-2)^n$ |
| `M3` | `LggrIV.neg_two_pow_eq` | `lean4/core.lean` | `MECHANIZED` | Representation $(-2)^n = 2^n \cdot (-1)^n$ |
| `M3` | `LggrIV.finite_stage_divisibility` | `lean4/core.lean` | `MECHANIZED` | Divisibility $2^n \mid (3x_n + 1)$ |
| `M3b` | `LggrIV.abs_x_formula` | `lean4/core.lean` | `MECHANIZED` | $3\|x_n\| = 2^n - (-1)^n$ |
| `M3b` | `LggrIV.repairCost_eq_abs` | `lean4/core.lean` | `MECHANIZED` | $c_n = \|x_n\|$ |
| `M3b` | `LggrIV.repair_cost_minimum` | `lean4/core.lean` | `MECHANIZED` | $\|x_n\|$ is minimal in the class $x_n + k 2^n$ |
| `M4` | `LggrIV.thread_compatibility` | `lean4/core.lean` | `MECHANIZED` | Successive compatibility $2^n \mid (x_{n+1} - x_n)$ |
| `M5` | `LggrIV.no_integral_global_solution` | `lean4/core.lean` | `MECHANIZED` | Impossibility of an integral global lift |
| `M7a` | `LggrIV.reflection_descent_criterion` | `lean4/core.lean` | `MECHANIZED-DEFINITION` | Definition unfolding by `rfl`. It does not prove that a preimage meets the original demand |
| `M7b` | `LggrIV.valid_reflection_iff` | `lean4/core.lean` | `MECHANIZED` | Image faithfulness yields a valid preimage exactly when some preimage exists. Injectivity is not assumed |
| `M8a` | `LggrIV.overlap_dual_residual` | `lean4/core.lean` | `MECHANIZED` | Maximum overlap is at most the list length |
| `M8b` | `LggrIV.overlap_dual_residual` | `lean4/core.lean` | `MECHANIZED` | Nonempty list with full overlap has a common element |
| `M8c` | `LggrIV.overlap_dual_residual` | `lean4/core.lean` | `MECHANIZED` | Defined primal and dual integer expressions agree |
| `M8d` | manuscript Proposition 5.4 | manuscript | `PROSE` | $L^1$ simplex minimum $J^* = 2(B-k^*)$. Not a Lean theorem |
| `D1` | `LggrIV.FinDesc` | `lean4/core.lean` | `MECHANIZED-DEFINITION` | Finite descent definition |
| `D3` | `LggrIV.ReflectionDescent` | `lean4/core.lean` | `MECHANIZED-DEFINITION` | Completed demand and existence of some preimage |

`M8f` (general SDP) and `M8g` (general non-abelian derived-limit correspondence) are not established and have no Lean declarations. `alt_sign_pm` is an auxiliary lemma and is not part of the printed census.

## Axiom Censuses

From `lean4/axiom_report.txt` (Lean 4.35.0, 2026-12-15):

- `LggrIV.not_FinDesc_iff`: no axioms
- `LggrIV.stage_collision_witness`: no axioms
- `LggrIV.finite_notFinDesc_iff_collisions`: `[Quot.sound, propext]`
- `LggrIV.finite_stage_identity`: `[Quot.sound, propext]`
- `LggrIV.neg_two_pow_eq`: `[Quot.sound, propext]`
- `LggrIV.finite_stage_divisibility`: `[Quot.sound, propext]`
- `LggrIV.thread_compatibility`: `[Quot.sound, propext]`
- `LggrIV.no_integral_global_solution`: `[Quot.sound, propext]`
- `LggrIV.reflection_descent_criterion`: no axioms
- `LggrIV.valid_reflection_iff`: no axioms
- `LggrIV.abs_x_formula`: `[Quot.sound, propext]`
- `LggrIV.repairCost_eq_abs`: `[Quot.sound, propext]`
- `LggrIV.repair_cost_minimum`: `[Quot.sound, propext]`
- `LggrIV.finite_chain_limit_nonempty`: `[propext]`
- `LggrIV.overlap_dual_residual`: `[Quot.sound, propext]`

All printed declarations adhere to the whitelist (`Quot.sound`, `propext`). `Classical.choice` remains on the verifier whitelist and is not used by these reports.

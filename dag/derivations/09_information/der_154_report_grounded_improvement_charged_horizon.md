---
id: "DER-154"
code: "CW-REPORT-GROUNDED-IMPROVEMENT-CHARGED-HORIZON"
title: "Report-Grounded Strict Improvement: Collision, Finite-Carrier Bound and Charged Horizon"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "ReportGroundedImprovement"
lean_file: "fm/lean/Math/Order/ReportGroundedImprovement.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/report_grounded_improvement_verification.json"
parents:
  - "OWE-01"
  - "DER-26"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_report_grounded_improvement_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-154: Report-Grounded Strict Improvement: Collision, Finite-Carrier Bound and Charged Horizon

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction. A strict improvement relation that reads only a report with finitely many values cannot be strict for long along a trajectory. It is not an operational specification or a performed witnessing; it is not a statement about any agent, institution or physical system; and it says nothing about histories that the report does not record. (The DAG layer string of the node is `3_POST_SEAL_SEPARATION_AND_RETENTION`, that of its parent.)

**The model.** States `S`, a relation `gt : S → S → Prop` ("strictly better"), a report map `report : S → Nat`, and a trajectory `f : Nat → S`. `Grounded report gt`: `gt` is invariant when either argument is replaced by a state with the same report. A step `k` improves when `gt (f (k+1)) (f k)`.

**What is derived.**

1. For a transitive `gt`, a chain improving at every step below `m` has `gt` between any two of its first `m + 1` states.
2. If `gt` is also irreflexive and grounded, the reports along such a chain are pairwise different.
3. **Finite-carrier bound.** Task: keep improving strictly. Comparison class: all trajectories `Nat → S` under a grounded, irreflexive, transitive `gt` with every report below `n`. Cost measure: the number of consecutive improving steps from step 0. Bound: no trajectory improves at every step `k < n`. Sharpness: for every `n ≥ 1` a relation in the class improves at every step `k + 1 < n`, so `n` cannot be replaced by `n − 1`.
4. **Budget and charged horizon.** If every improvement strictly lowers a `Nat` budget `B`, some step `k < B 0 + 1` fails. Combined, with the same task and cost measure and the comparison class further restricted to trajectories charged to such a budget: some step `k < min n (B 0 + 1)` fails. Both parts of the minimum are attained by instances.
5. Negative fixture: with one report value, `gt y x := x < y` on `Nat` and the identity trajectory, the relation is irreflexive and transitive, every step improves, and it is not grounded. Grounding is used.

## §2. Derivation

Step 1 (chains). `chain_dominates`: from `htrans` and `hstep : ∀ k < m, gt (f (k + 1)) (f k)`, `∀ j ≤ m, ∀ i < j, gt (f j) (f i)`.

Step 2 (collision). `report_collision`: with `hirr`, `htrans`, `hg : Grounded report gt` and the same `hstep`, `∀ i j, i < j → j ≤ m → report (f i) ≠ report (f j)`. If two reports were equal, grounding would turn `gt (f j) (f i)` into `gt (f i) (f i)`.

Step 3 (finite carrier). `finite_carrier_bound` (extra hypothesis `hrep : ∀ s, report s < n`): `¬ ∀ k, k < n → gt (f (k + 1)) (f k)`. The reports of the first `n + 1` states would be `n + 1` pairwise different values below `n`; the count is `pigeonhole_inj_le` of DER-26. No decidability is used. `finite_carrier_bound_exists` (under `DecidableRel gt`): `∃ k, k < n ∧ ¬ gt (f (k + 1)) (f k)`.

Step 4 (sharpness). `capDom m` on `Nat` with report `capReport m` is grounded, irreflexive and transitive: `capDom_grounded`, `capDom_irrefl`, `capDom_trans`. `finite_carrier_bound_sharp` (`1 ≤ n`): every `capReport (n - 1) s < n`; `capDom (n - 1) (k + 1) k` for all `k + 1 < n`; and `¬ capDom (n - 1) n (n - 1)`.

Step 5 (budget). `budget_horizon`: from `hcharge : ∀ k, gt (f (k + 1)) (f k) → B (k + 1) < B k`, `¬ ∀ k, k < B 0 + 1 → gt (f (k + 1)) (f k)`. No assumption that `B` never increases is used.

Step 6 (charged horizon). `charged_horizon`: under the hypotheses of steps 3 and 5 together, `¬ ∀ k, k < min n (B 0 + 1) → gt (f (k + 1)) (f k)`. `charged_horizon_sharp` (`m + 1 = min n (c + 1)`): the capped relation has reports below `n`, each of its improvements lowers the budget `c − k`, and it improves at every step `k + 1 < min n (c + 1)`. `carrier_binding_instance`: `n = 4`, `c = 10`, the minimum is 4 through the carrier. `budget_binding_instance`: `n = 10`, `c = 3`, the minimum is 4 through the budget.

Step 7 (negative fixture). `grounding_necessary`: the five conjuncts described in §1, item 5.

## §3. Lean Correspondence

Module `ReportGroundedImprovement` in `fm/lean/Math/Order/ReportGroundedImprovement.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/report_grounded_improvement_verification.json`: the receipt records 14 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 14. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 14 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `chain_dominates`
- `report_collision`
- `finite_carrier_bound`
- `finite_carrier_bound_exists`
- `capDom_grounded`
- `capDom_irrefl`
- `capDom_trans`
- `finite_carrier_bound_sharp`
- `budget_horizon`
- `charged_horizon`
- `charged_horizon_sharp`
- `carrier_binding_instance`
- `budget_binding_instance`
- `grounding_necessary`

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `DER-26` (derives): Imports OmegaCodex.ProfilePreorderAndGenerator and uses pigeonhole_inj_le for the finite carrier bound.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of the CW repository at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`, `papers/000_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean` and `ReviewCountermodels.lean`. The charged horizon is written fresh against `papers/research/source_repo_support/quantum_relational_rsi/OmegaQuantumRelationalRsi/Core.lean`, which the header describes as Mathlib text that was never elaborated; the statements here are compiled, not ported. The header also names the test `test_finite_alphabet_is_not_a_finite_unbounded_history` of `code/tests/test_finite_limits.py`. The module imports `ProfilePreorderAndGenerator` (DER-26).

Differences from the source, as recorded: the finite-prefix form replaces the infinite trajectory and the `DecidableEq` carrier list; the source bound `k ≤ card` holds and is not sharp, the sharp form being `k < n`; every improvement is charged directly, with no purification predicate, and the sharp budget part is `k < B 0 + 1`; no `Fintype`.

Named modelling inputs (not Lean axioms): the state type, the strict relation and the report map are supplied, and nothing says they model anything; grounding and charging are hypotheses; the report carrier is `{0, …, n − 1}` in `Nat`.

## §6. Limits and What Is Not Claimed

- The bound counts consecutive improving steps from step 0 under a relation that is grounded in the report. A relation that reads more than the report is outside the class (`grounding_necessary`).
- A finite report alphabet does not bound histories unless the report records the whole stored configuration. That remark is prose in the module header, not a theorem.
- OPEN/OWED, as recorded: the source's alignment countermodel `succ_is_structurally_aligned` is not carried (its notion of alignment differs from `Grounded`); the purification-event count is not carried.
- Not claimed: anything about self-improving systems, agents or their limits. The statement is about a relation, a report map and a trajectory.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.

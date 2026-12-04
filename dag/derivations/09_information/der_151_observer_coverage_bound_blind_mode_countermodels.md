---
id: "DER-151"
code: "LGGR-OBSERVER-COVERAGE-BOUND-BLIND-MODE-COUNTERMODELS"
title: "Observer-Bundle Coverage Bound, Blind-Mode Countermodels and Quotient-Versus-Raw Fixture"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.ObserverCoverage"
lean_file: "fm/lean/Math/WitnessedDifference/ObserverCoverage.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_observer_coverage_verification.json"
parents:
  - "OWE-01"
  - "DER-69"
  - "TFQ-0666"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_observer_coverage_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-151: Observer-Bundle Coverage Bound, Blind-Mode Countermodels and Quotient-Versus-Raw Fixture

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction (what a bundle of weighted observers can and cannot bound). It is not an operational specification of a controller, not a performed witnessing, and not a statement about any detector, system or institution.

**The model.** A cochain is a list of integers `c : List Int`. An observer is a record with a list of `Nat` weights and a `Nat` tolerance. Its weighted L1 norm is

    wnorm ws cs = Σ_k ws[k] · |cs[k]|,

stopping at the end of the shorter list. An observer admits a transition `c → c'` when `wnorm weights c' ≤ wnorm weights c + tol`. A bundle is a list of observers; it admits a transition when every member does (`BundleAdmissible`). `JointlyAdequate b m`: every coordinate `k < m` has some observer in `b` with positive weight on `k`.

**What is derived.**

1. One observer: a coordinate with weight `w` and value `v` satisfies `w·|v| ≤ wnorm`; so an admitting observer bounds each weighted coordinate of the image by its norm of the source plus its tolerance.
2. **Coverage bound.** Task: bound a coordinate of the image cochain `c'`. Comparison class: all pairs `c, c'` of integer lists with a jointly adequate bundle and a bundle-admissible transition. Bounding quantity: the weighted L1 norm of `c` plus the tolerance of the chosen observer. Statement: every coordinate `k < m` has an observer `o` in the bundle whose weight on `k` is some `w > 0` with `w·|c'_k| ≤ wnorm o.weights c + o.tol`; since `w ≥ 1`, also `|c'_k| ≤ wnorm o.weights c + o.tol`. This is an upper bound. **No minimum is claimed.**
3. Blind mode. The bundle with weights `[1,0,0]`, `[0,1,0]` and tolerance 0 admits `[1,1,0] → [0,0,K]` for every `K`; the coordinate bound fails for it when `K ≥ 2`; it is not jointly adequate on 3 coordinates. Adding an observer with weights `[0,0,1]` makes the bundle jointly adequate and rejects the transfer for every `K ≥ 1`.
4. Ceiling lemmas: the maximum of the observers' norms bounds each member's norm; an excess on one observer refutes the ceiling; an empty bundle covers nothing.
5. Quotient against raw. On one edge with coboundary `d0 (p0, p1) = p1 − p0`, for every `M` there is a `t` whose residual against the hand-supplied potential `(0, t)` is zero while the raw weight-1 coordinate exceeds `M`. A zero residual against a supplied potential bounds no raw coordinate.

## §2. Derivation

Step 1 (one observer). `coord_le_weightedNorm`: from `ws[k]? = some w` and `cs[k]? = some v`, `w * v.natAbs ≤ wnorm ws cs`. `observer_bounds_coordinate`: from `ObsAdmissible o c c'`, `o.weights[k]? = some w` and `c'[k]? = some v`, `w * v.natAbs ≤ wnorm o.weights c + o.tol`.

Step 2 (the bundle). `bundle_relative_non_tearing` (hypotheses `JointlyAdequate b m`, `BundleAdmissible b c c'`):

    ∀ k < m, ∀ v, c'[k]? = some v → ∃ o ∈ b, ∃ w, o.weights[k]? = some w ∧ 0 < w ∧ w * v.natAbs ≤ wnorm o.weights c + o.tol.

`bundle_non_tearing_unit_bound`: the same with conclusion `v.natAbs ≤ wnorm o.weights c + o.tol`. `transfer_rejected_on_excess`: if some observer of the bundle has `wnorm o.weights c + o.tol < w * v.natAbs` on a coordinate, the bundle does not admit the transition.

Step 3 (blind mode). `blindBundle_unmonitored_coord2`: every observer of `blindBundle` has weight 0 on coordinate 2. `blind_transfer_admitted (K)`: `BundleAdmissible blindBundle [1, 1, 0] [0, 0, K]`. `blindBundle_bound_fails` (`2 ≤ K`): no observer of the blind bundle satisfies the unit bound for `K`. `blindBundle_not_jointly_adequate`: `¬ JointlyAdequate blindBundle 3`. `adequateBundle_is_jointly_adequate`: `JointlyAdequate adequateBundle 3`. `adequate_bundle_rejects_transfer` (`1 ≤ K`): the adequate bundle does not admit the transfer.

Step 4 (ceiling). `worstPhi b c` is the maximum of the observers' norms. `worstPhi_ge_mem`: each member's norm is at most it. `max_bounds_each`: `worstPhi b c' ≤ M` and `o ∈ b` give `wnorm o.weights c' ≤ M`. `excess_not_ceiling`: `M < wnorm o.weights c'` for some `o ∈ b` gives `¬ CeilingAdmitted b c c' M`. `empty_not_jointly_adequate`: `0 < m → ¬ JointlyAdequate [] m`.

Step 5 (quotient against raw). `quotient_residual_bounds_no_raw_coordinate (M)`: `∃ t : Int, resid t (0, t) = 0 ∧ M < wnorm rawObs.weights [t]`. `raw_bundle_rejects_shift` (`1 ≤ t`): the raw weight-1 observer does not admit `[0] → [t]`. The two halves for every `t` are `quotient_zero_for_every_t` and `raw_coordinate_of_every_t`.

Step 6 (the truncation admission as a fixture). `wnorm_truncates_to_shorter_list`: `wnorm [1, 5] [3] = 3 ∧ wnorm [2] [1, 7, 9] = 2`. Coordinates beyond the weights are not counted.

## §3. Lean Correspondence

Module `WitnessedDifference.ObserverCoverage` in `fm/lean/Math/WitnessedDifference/ObserverCoverage.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_observer_coverage_verification.json`: the receipt records 20 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 14; none: 1; propext: 5. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 20 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `coord_le_weightedNorm`
- `observer_bounds_coordinate`
- `bundle_relative_non_tearing`
- `bundle_non_tearing_unit_bound`
- `transfer_rejected_on_excess`
- `blind_transfer_admitted`
- `blindBundle_bound_fails`
- `blindBundle_not_jointly_adequate`
- `blindBundle_unmonitored_coord2`
- `adequateBundle_is_jointly_adequate`
- `adequate_bundle_rejects_transfer`
- `worstPhi_ge_mem`
- `max_bounds_each`
- `excess_not_ceiling`
- `empty_not_jointly_adequate`
- `quotient_residual_bounds_no_raw_coordinate`
- `raw_bundle_rejects_shift`
- `wnorm_truncates_to_shorter_list`

Supporting statements bound to the node: `quotient_zero_for_every_t`, `raw_coordinate_of_every_t`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `DER-69` (extends_to): FunctionalClassification has a single-observer BlindSpot; here a bundle of weighted observers with a blind coordinate and its coverage repair.
- from `TFQ-0666` (extends_to): DistinctImageCompletion.quotient_row_hides_realizable_defect is the same quotient-versus-raw pattern on another carrier; cited, not imported.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of LGGR at revision `0b026fac77076df047bcc77f2dfd6533d9e91f11`, folder `papers/140_observer_robust_control_of_obstruction_diagnostics`: `lean4/ObserverRobustControlCore.lean`, `lean4/JointDetectorAdequacy.lean` and `code/tests/test_coordinate_scope.py`. The PFP mirror at `8050c66900899771766f33e8f5fdd200b7dd9120`, `papers/non_pfp/008_observer_robust_control_of_obstruction_diagnostics`, has identical Lean files (the header records a recursive `diff`).

Differences from the source, as recorded:

- The source's `bundle_relative_non_tearing` left the weight `w` untied to the observer's weight on coordinate `k`, so it gave only the unit bound. Here the conclusion carries `o.weights[k]? = some w`. This is a repair of the source statement.
- The source's `ceiling_bounds_each` took a ceiling-admitted hypothesis whose admissibility part was unused; it is restated as `max_bounds_each` from the ceiling alone.
- `transfer_rejected_on_excess` is the source's `transfer_detected_and_rejected`.
- Coordinates are read with `l[k]?`; observers carry no name.
- The source's quotient-against-raw claim was checked in Python only. Here it is a statement over `Int` for all `t`, with the residual taken against a hand-supplied potential. No residual minimisation is defined.

Named modelling inputs (not Lean axioms): `Nat` weights and `Int` cochains as lists (rational data would be scaled to `Int`; no real-valued version); the norm truncates to the shorter list; raw norm with no quotient minimisation; the declared 3-coordinate bundle with zero tolerances; the hand-supplied one-edge incidence map and potential.

The edges from DER-69 and TFQ-0666 record the same pattern on other carriers; neither is imported.

## §6. Limits and What Is Not Claimed

- No minimum is claimed. The coverage statement is an upper bound on image coordinates, and it needs joint adequacy (`blindBundle_bound_fails`).
- The quotient statement uses a supplied potential. "Zero residual" here means exactness against that potential; the quotient seminorm is not defined and not minimised.
- OPEN/OWED, as recorded: residual minimisation over a quotient; covered-transfer-and-drift behaviour over many steps; any LP or floating-point observer.
- Not claimed: any reading about detectors, controllers or institutions; any real-valued norm.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.

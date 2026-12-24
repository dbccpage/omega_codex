# CH-S4B-01 — A stationary finite pair with matter-sensitive Spin(2) readout

**Statement**

On the 24-pentachoron lapse-2 sandwich, there are two stationary fixtures for the oriented Regge action with a charged hinge-cycle mode. They share the same geometric boundary. Substituting the second matter inlet into the first geometry changes its edge residual, and the two stationary fixtures give distinct normalized phase readouts.

**Holds On (Terms)**

`holds_on` includes the fixed signed boundary intervals, the one interior edge, regular oriented Lorentzian Gram and angle branches, a charged mode with hinge-area stiffness, a fixed inlet face, and a calibrated reference arm on the sector-wise sheet with flat-limit holonomy `−1`. The matter comparison varies only the inlet intensity. The two cases use the same action and orientation. [Exact comparison and action](s4b_coupled_capstone.md)

**Discharges / Extends**

Extends the finite fixture of `DER-16579` to a coupled variation in the stated family. It supplies scoped evidence for `OWE-10710` and `OWE-10711`. The executed comparison and theorem dependencies are recorded here. The full capstone remains `UNRESOLVED` under the G1–G8 contract. [Capstone contract](capstone_contract.md) · [Crossover report comparison](conformal_crossover_claim.md)

**Counterexamples / Excluded Scope**

countermodel: with all 64 boundary edge intervals fixed, the old `starB` rejects both fixtures although each has 24 Lorentzian cells and an oriented nondegenerate chosen hinge star.

obstructs: reusing the old orthogonality and sine lookup as a test for a varying metric on this fixed boundary.

The new test establishes phase sensitivity for a calibrated detector and finite stationarity on the declared branch. General Lorentzian branch coverage, operational records and encounter terms remain open.

**Lean / Rust / Receipt Pointers**

Lean proves `fixture_inertia`, `old_star_refuses_nonzero_offsets`, `wrong_signature_refused`, `balanced_load_stationary`, and `changed_load_moves_residual`, each with `{propext, Quot.sound}`. The five Python controls and the Rust exact-enclosure replay pass on the shared fixture. [Lean](../lean4/review/S4bCoupledCapstone.lean) · [Fixture](../evidence/s4b_fixture.json) · [Controls](../code/python/test_s4b_coupled_capstone.py) · [Rust](../../../code/rust/checks/checks_g07/tests/test_chalmers_s4b_coupled_capstone.rs)

## Branch certificate scope against OWE-10710

This section records the later interval certificate. It leaves the statement above unchanged. AuthorityEffect: None. `discharges_obligation` is false, so OWE-10710 stays open.

The certificate covers the same 24 cells, 64 fixed boundary squares, and one interior edge. On the offset interval `[1/12, 1/4]` every cell has constant leading-minor signs and sample inertia `(1, 3, 0)`. The eight hinges that contain the interior edge stay timelike, with library light-cone count 0, so the spacelike four-crossing predicate has no varied hinge to apply to. The chosen-sheet detector enclosure is the decimal image `[-0.011701, 0.011711]`. The wrong-sheet enclosure is `[3.988289, 4.011701]`. The flipped-bond control negates both components of the first short-arc factor, the same sign flip as `evaluate(..., flip_first_lift=True)`. That control meets the wrong-sheet enclosure: both contain the pilot flipped readout at offset `1/10`, and the chosen sheet stays separated from both. They are not three pairwise disjoint detector intervals. On this whole interval the vector-return enclosure contains `I` and excludes `-I`, so `s4b_reversal_distinguished` is false.

The subintervals `[1/12, 1/8]` and `[1/6, 1/4]` contain the historical offsets `1/10` and `1/5`. On each of them the vector return excludes both `I` and `-I`, so reversal is distinguished there. Separately, the rational return `R(3/5, 4/5)^6` distinguishes reversal, the identity and the half-turn do not, and conjugation by `R(3/5, -4/5; 4/5, 3/5)` preserves that distinction.

The sector-wise flat limit is spin `-1`: the cosines `3/5` and `4/5` are complementary, the third cosine is `0`, and the short-arc half-angle sum is `π`. The earlier `stepLift` flat value is `(1, 0)` in `fm/lean/Math/WitnessedDifference/JointLorentzianCausalSpinor.lean`. An outward enclosure of the spin product at offset `0` contains `-1` and excludes `+1`. Offset `3` is refused before a Lorentzian complex is built. Offset `1/10` still builds.

Executable check: `py -3.12 -m pytest code/tests/test_s4b_branch_certificate.py` from `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity` (9 passed) and `mypy --strict` on `s4b_branch_certificate.py` (no issues). The `stepLift` line is a source inspection. No Lean file in this certificate was edited. [Certificate](../../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/src/gr_l1/domain/regge/s4b_branch_certificate.py) · [Test](../../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests/test_s4b_branch_certificate.py)

## Inlet solve scope against OWE-10711

The inlets `349/10` and `166/5` are declared before the edge search. Their search windows `[19/200, 21/200]` and `[19/100, 21/100]` sit inside the branch certificate above. The solved brackets are `[507/5120, 162241/1638400]` and `[326001/1638400, 163001/819200]`. On each bracket the residual enclosures have signs `+1` and `-1`, so a stationary offset exists in the bracket. The residual derivative is not enclosed, so local uniqueness is unresolved. The transported readout enclosures on those brackets are disjoint. Evaluating the other inlet at each solved bracket leaves a residual enclosure with one strict sign. The flipped-bond run of inlet `349/10` on the first window is refused with `RESIDUAL_SIGN`. Inlet `10000` on that same window with the flipped sheet is accepted, and its readout enclosure contains both endpoint readouts. The offset window `[5/2, 7/2]` is refused with `INVALID_LORENTZIAN_1_3_SIGNATURE` before a root is accepted. The committed fixture is read and compared with the fresh solve. The test does not rewrite it. Regeneration is the explicit command `py -3.12 experiments/ana_000_to_chalmers/code/python/test_s4b_inlet_solve.py --write-fixture`. AuthorityEffect: None. `discharges_obligation` is false, so OWE-10711 stays open. The capstone remains `UNRESOLVED`.

Executable checks: `py -3.12 -m unittest discover -s experiments/ana_000_to_chalmers/code/python -p test_s4b_inlet_solve.py` (9 passed). The Rust sibling command is `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_chalmers_s4b_inlet_solve`. It was not rerun in this repair because another Lake build was active. The Rust sibling replays the cosine-formula readout and stress against the Python gravity bounds and does not recompute Gram inertia. [Solve](../code/python/s4b_coupled_capstone.py) · [Fixture](../evidence/s4b_inlet_solve_fixture.json) · [Rust](../../../code/rust/checks/checks_g07/tests/test_chalmers_s4b_inlet_solve.rs)

## Independent update check on the inlet family

Supplied terms: interior edge `(6, 15)`, 64 fixed boundary squares, declared inlet `349/10`, sheet `sector_wise_short_arc`, and branch interval `[1/12, 1/4]`. The checker recomputes `g + B s`, the signed hinge action, and the absolute curvature mass from the supplied gravity, stress, and hinge intervals. It checks that the declared offsets lie in a certified branch. It does not recompute those intervals from the offsets, so a record that reuses one offset's intervals under another offset's labels can still be accepted. A caller `accepted` flag is outside the digest. AuthorityEffect: None. The comparison class is one interior-edge step on the 24-cell family.

The measured step from offset `1/8` to `1/10` is accepted. Both residual enclosures are strictly negative, and the whole after enclosure lies strictly closer to zero than the whole before enclosure. Outward rounding of the exact pairs to 12 decimal places gives residual before `[-0.000699648481, -0.000699648477]`, residual after `[-0.000021182196, -0.000021182192]`, signed action `[-0.273182229858, -0.273182229834]`, and curvature mass `[0.277761533341, 0.277761533365]`. Eight active hinges are summed. Offsets `1/8`, `1/10`, and `1/5` each report 64 boundary edges. The step from `1/10` to `1/5` on the same inlet is refused with `NOT_IMPROVING`.

The exact primal–dual certificate covers the weighted one-row model `F0 + J z` with supplied coefficient `J = 1`. On the accepted step its objective is `0`, and that model step lies inside the supplied budget. `covers_nonlinear_residual` is false. `toy_remainder_proved` is false. The residual derivative is still not enclosed, so the acceptance is an improving-step certificate on these enclosures and is not a local-uniqueness result. OWE-10711 stays open.

The same checker refuses proposed offset `3` with `STEP_OUTSIDE_BRANCH`, sheet `flipped_bond` with `WRONG_SHEET`, a replaced digest with `DIGEST_MISMATCH`, a float endpoint with `FLOAT_FORBIDDEN`, and branch window `[5/2, 7/2]` with `INVALID_LORENTZIAN_1_3_SIGNATURE`. The float update in `regge_residual.py` stays outside this certificate.

Base revision `c216f621531ccee9e616b44c738758c76a24adf9`.

Executable checks, from the worktree: `py -3.12 -m pytest code/tests/test_regge_update_checker.py` in `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity` (4 passed) and `py -3.12 -m unittest discover -s experiments/ana_000_to_chalmers/code/python -p test_s4b_update_check.py` with `PYTHONPATH=atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/src` (4 passed). `mypy --strict` on `regge_update_checker.py` reported no issues. `ruff check` on the checker and its synthetic test reported no issues.

Source inspection: `regge_update_checker.py` contains neither `solve_edge_for_inlet` nor `evaluate_regge_equation_step` nor `s4b_coupled_capstone`, and it does not call `verify_quadratic_1d_fixture`. [Checker](../../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/src/gr_l1/domain/regge/regge_update_checker.py) · [Synthetic test](../../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/code/tests/test_regge_update_checker.py) · [S4b consumer](../code/python/test_s4b_update_check.py)

## Capstone status against G1–G8

The historical `UNRESOLVED` sentence in [capstone_contract.md](capstone_contract.md) stays in place. AuthorityEffect: None.

G1 reuses the inhabited 24-pentachoron complex and adds no common model of participant records. G1 stays open. G2 records the inlet-driven pair as scoped evidence toward `OWE-10711`, with `discharges_obligation` false. G2 stays open. G3 records the branch sheet and detector transport as scoped evidence toward `OWE-10710`, with `discharges_obligation` false. G3 stays open. G4, G5, G6, and G7 are unchanged and open. G8 is open: these slice receipts are not the single capstone receipt, no Lean file in this chain was edited, and no DAG row was added. The republication checklist gate was not run. The capstone remains `UNRESOLVED`.

## Participation-record replay

A later run reads the same certified enclosures and scores one fixed policy with the record retained, erased, and exchanged. The table and the G5–G7 verdicts are in `s4b_participation_record.md`. AuthorityEffect: None. `discharges_obligation` is false. The capstone remains `UNRESOLVED`.

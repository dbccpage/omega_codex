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

The certificate covers the same 24 cells, 64 fixed boundary squares, and one interior edge. On the offset interval `[1/12, 1/4]` every cell has constant leading-minor signs and sample inertia `(1, 3, 0)`. The eight hinges that contain the interior edge stay timelike, with library light-cone count 0, so the spacelike four-crossing predicate has no varied hinge to apply to. The chosen-sheet detector enclosure is the decimal image `[-0.011701, 0.011711]`. The wrong-sheet enclosure is `[3.988289, 4.011701]`. The flipped-bond enclosure is `[3.184450, 3.206350]`. Those three intervals are pairwise disjoint. On this whole interval the vector-return enclosure contains `I` and excludes `-I`, so `s4b_reversal_distinguished` is false.

The subintervals `[1/12, 1/8]` and `[1/6, 1/4]` contain the historical offsets `1/10` and `1/5`. On each of them the vector return excludes both `I` and `-I`, so reversal is distinguished there. Separately, the rational return `R(3/5, 4/5)^6` distinguishes reversal, the identity and the half-turn do not, and conjugation by `R(3/5, -4/5; 4/5, 3/5)` preserves that distinction.

The sector-wise flat limit is spin `-1`: the cosines `3/5` and `4/5` are complementary, the third cosine is `0`, and the short-arc half-angle sum is `π`. The earlier `stepLift` flat value is `(1, 0)` in `lean4/WitnessedDifference/JointLorentzianCausalSpinor.lean`. An outward enclosure of the spin product at offset `0` contains `-1` and excludes `+1`. Offset `3` is refused before a Lorentzian complex is built. Offset `1/10` still builds.

Executable check: `py -3.12 -m pytest code/tests/test_s4b_branch_certificate.py` from `experiments/general_relativity` (8 passed) and `mypy --strict` on `s4b_branch_certificate.py` (no issues). The `stepLift` line is a source inspection. No Lean file in this certificate was edited. [Certificate](../../general_relativity/src/gr_l1/domain/regge/s4b_branch_certificate.py) · [Test](../../general_relativity/code/tests/test_s4b_branch_certificate.py)

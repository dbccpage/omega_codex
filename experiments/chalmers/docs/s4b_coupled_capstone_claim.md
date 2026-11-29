# CH-S4B-01 — A stationary finite pair with matter-sensitive Spin(2) readout

**Statement**

On the 24-pentachoron lapse-2 sandwich, there are two stationary fixtures for the oriented Regge action with a charged hinge-cycle mode. They share the same geometric boundary. Substituting the second matter inlet into the first geometry changes its edge residual, and the two stationary fixtures give distinct normalized phase readouts.

**Holds On (Terms)**

`holds_on` includes the fixed signed boundary intervals, the one interior edge, regular oriented Lorentzian Gram and angle branches, a charged mode with hinge-area stiffness, a fixed inlet face, and a calibrated reference arm on the sector-wise sheet with flat-limit holonomy `−1`. The matter comparison varies only the inlet intensity. The two cases use the same action and orientation. [Exact comparison and action](../../chalmers_gr_sr_qm_qualia_review/s4b_coupled_capstone.md)

**Discharges / Extends**

Extends the finite fixture of `DER-16579` to a coupled variation in the stated family. It supplies scoped evidence for `OWE-10710` and `OWE-10711`. The executed comparison and theorem dependencies are recorded here. The full capstone remains `UNRESOLVED` under the G1–G8 contract. [Capstone contract](capstone_contract.md) · [Crossover report comparison](conformal_crossover_claim.md)

**Counterexamples / Excluded Scope**

countermodel: with all 64 boundary edge intervals fixed, the old `starB` rejects both fixtures although each has 24 Lorentzian cells and an oriented nondegenerate chosen hinge star.

obstructs: reusing the old orthogonality and sine lookup as a test for a varying metric on this fixed boundary.

The new test establishes phase sensitivity for a calibrated detector and finite stationarity on the declared branch. General Lorentzian branch coverage, operational records and encounter terms remain open.

**Lean / Rust / Receipt Pointers**

Lean proves `fixture_inertia`, `old_star_refuses_nonzero_offsets`, `wrong_signature_refused`, `balanced_load_stationary`, and `changed_load_moves_residual`, each with `{propext, Quot.sound}`. The five Python controls and the Rust exact-enclosure replay pass on the shared fixture. [Lean](../../chalmers_gr_sr_qm_qualia_review/lean4/S4bCoupledCapstone.lean) · [Fixture](../../chalmers_gr_sr_qm_qualia_review/evidence/s4b_fixture.json) · [Controls](../../chalmers_gr_sr_qm_qualia_review/test_s4b_coupled_capstone.py) · [Rust](../../../code/rust/checks/checks_g07/tests/test_chalmers_s4b_coupled_capstone.rs)

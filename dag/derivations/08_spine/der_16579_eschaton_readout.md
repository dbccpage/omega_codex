# DER-16579: Recovering the readout of a finite lift

- **Statement** In the supplied spin lift, the star and projected base vector can coincide while the calibrated readings differ. Among fixed-width Boolean tags, the sheet bit attains the minimum width of one for decoding that reading.

- **Holds On (Terms)** `S0_lean_core_host`, `metric_simplex_edge_table_terms`, `lorentzian_interval_terms`, `pythagorean_normal_rotation_terms`, `hinge_orientation_gluing_terms` and `clock_phase_calibration_terms`. The tag task fixes the model, coarse report, readout and cost per Boolean coordinate.

- **Discharges / Extends** The S7.4 archive comparison locates this maintained result at the single added path in the requested Omega Lean population between the two source pins.

- **Counterexamples / Excluded Scope** Two traversals on the equilateral star take amplitude 1 to −1. Both project to 1 while their readings are 4 and 0. This blocks decoding the readout from the coarse report. Physical realization and reciprocal registration would require further terms.

- **Lean / Rust / Receipt Pointers** [Spin proof](../../../fm/lean/Math/WitnessedDifference/JointLorentzianCausalSpinor.lean) · [Compiler receipt](evidence/lean_receipts/wdp_joint_lorentzian_causal_spinor_verification.json) · [Lesson and campaign audit](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Campaign_Audit.md).

countermodel: The initial and twice-traversed equilateral lifts share a star and projected vector but have different readouts.

obstructs: A decoder on these coarse reports alone cannot return the calibrated reading on every state.

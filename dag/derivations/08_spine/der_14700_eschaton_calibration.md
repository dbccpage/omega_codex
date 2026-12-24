# DER-14700: Reading a scale from a cone

- **Statement** Over the rational plane the two null lines and the prescribed value one at (1,0) determine a quadratic form uniquely. A scale-two dilation preserves the future cone and multiplies the reference squared interval by four. The quartic t⁴−x⁴ satisfies the same null tests and unit reference while failing the stated boost test.

- **Holds On (Terms)** `S0_lean_core_host` and `lorentzian_interval_terms`. The plane, time orientation, comparison class of forms, chosen reference and normalized boosts are supplied. DER-384 separately uses a finite connected graph of matched clock offsets.

- **Discharges / Extends** S7.1 relates the terms of the existing quadratic calibration result to the separate closed-walk criterion for consistent clock origins and the archived two-rate clock.

- **Counterexamples / Excluded Scope** Agreement on the future cone leaves scale free. Allowing a quartic also defeats uniqueness after matching a single time unit. Neither model supplies a physical calibration event.

- **Lean / Rust / Receipt Pointers** [Cone owner](../../../fm/lean/Math/WitnessedDifference/ConeIntervalCalibration.lean) · [Cone receipt](evidence/lean_receipts/wdp_cone_interval_calibration_verification.json) · [Clock owner](../../../lean4/WitnessedDifference/ClockComparison.lean) · [Lesson](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Clock_and_Cone.md). The lesson reuses the recorded scoped compiler evidence.

countermodel: At (1,0) the quadratic and quartic read one. The normalized boost (5/3,4/3) preserves the quadratic reading and sends the quartic reading to 369/81.

obstructs: A shared null locus and one unit reference cannot pick a boost-invariant interval from unrestricted scalar readouts.

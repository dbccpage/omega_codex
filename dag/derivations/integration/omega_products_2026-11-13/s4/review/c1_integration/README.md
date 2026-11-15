# C1 integration regression receipts

The LGGR I C1 slice adds a default Lean target in `lakefile.toml`. Both S3 and S4 bind that whole configuration, so their earlier receipts no longer describe the current source closure. These new receipts come from actual execution of the existing comparison, theorem/axiom audit and mutation suites. Earlier S3 and S4 receipts remain unchanged.

The only changes to the S3/S4 tests are the explicit receipt destination and explanatory comments. No product definition, circuit, theorem statement or acceptance assertion changes. Record with `OMEGA_S4_REVIEW_RECORD_RECEIPTS=1`, then unset it and run both required gates to verify the saved receipts. This is software and synthetic evidence; it contains zero physical measurements.

# F2 helper review

Review by the implementation author; no independent review is asserted.

- Source: the full archived helper and test files are hash-bound. The original two calls, default 1e-4 bit pattern and argument order are checked directly.
- Semantics: strict comparison, absolute value, separate product rounding, signed/zero/negative tolerance and nonfinite values retain the source scalar behavior. The implementation stays in the check crate; no float enters the exact mathematical kernel.
- Independent arithmetic: the unconditional oracle uses Lean core Float.Model software operations. It binds every row and bit pattern for 729 cases, rejects 15 corrupted tables, and evaluates three exact rational source values using the existing ActivationScore definitions. This is finite execution evidence, not a proof for every binary64 input or Python object.
- Controls: eight alternatives have counterexamples, including a fused multiply-add variant. The original helper itself is still only an approximate residual check.
- Reuse: the current 44-theorem LocalCalculus and 15-theorem ActivationScore modules and their receipts remain byte-exact. Their own five enabled tests and both receipt verifications pass freshly. No theorem is copied into a conflicting DAG identifier.
- Integration: DER-9126 names the helper source, test and evidence. The mathematical statement, node/edge/module/theorem totals, published archive and historical receipts remain unchanged. Current audit/catalog and repository gates are recorded in validation.json.
- Remaining: literal real-valued host and derivative compatibility. Complete import and LGGR deletion eligibility stay false.

# U0 integration and concurrent F2 import

This is review by the implementation author. The 9262b75 integration retains every incoming node, edge and Lean inventory entry, DER-9125, all eight proof inputs, fifteen numerical inputs and 34 previously published evidence files. Full Lean and six required Cargo gates passed. All ten affected graph targets passed (246 tests) after correcting the inherited 80-versus-81 OWED expectation; the failed run remains recorded.

During final remote refresh, main advanced to e544387c through PR #165. It independently assigns DER-9125 and DER-9126 to LocalCalculus and ActivationScore. This branch cannot be merged as-is: the IDs and evidence paths collide, and overlapping proofs must be reused from current main. PR #167 is draft. The saved proof implementation and evidence remain available for exact comparison; no source or paper is deleted. The separate F2 draft is saved at 79ee79b056903d6a3ab08639c0ca713ff6c6aad3.

This integration record validates the named older base only. It gives no current-main merge clearance, complete F2 import, or LGGR deletion eligibility.

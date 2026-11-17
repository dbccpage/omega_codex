# Rust and Python checkers

Milestone m10. Date read: 2026-11-16, revised 2026-11-17. Comparison base: origin/main 2d0b4ca302e5de4a207d7a393d41955a83eb9a82.

The node is DER-10050, status RUST_VERIFIED: it has no Lean module. The source checker is ported to code/rust/checks/checks_g03/src/bqnf_exactness.rs, listed under rust_modules, and the test test_snf_retirement_m10.rs runs it against an independent i128 sum and an independent potential check. The check cites nonzero_circulation_rules_out_potential, recorded as DER-10002, and a derives link runs from DER-10002 to DER-10050.

DER-10050 sits on band B-GEO and off rungs R1 through R7. It has one requires_admission link from OWE-01, which does not place it on a rung.

The finite checker refuses a nonzero circulation as exact. The shared fixtures are a zero defect, a nonzero exact defect, an unfilled cycle with weights 1, 1, 1, a filled triangle with weights 1, 0, 0, and a disconnected exact graph. The disconnected fixture keeps an independent additive constant on the second component. Targeted rows also cover two parallel arrows, two antiparallel arrows, a one-arrow loop, and a witness whose arrow index or endpoint is outside the graph. Overflow is a refusal, not a wrapped value. The checker does not read faces.

The source file code/rust/src/lib.rs at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16. The source file code/rust/tests/bqnf_checker.rs at that commit has sha256 852b8352ee5ce76680213da64d90d85a2fe3d878f2fbf4ac594dc548bad0fdf6. Those two rows are bqnf.rust_exactness_checker.

code/python/replay_bqnf.py is none. The simulator replay is archived and this repo does not import Python. The file was not copied and was not run.

Empty files code/python/.gitkeep, code/python/tests/.gitkeep, code/rust/.gitkeep, and code/rust/tests/.gitkeep are none. Each holds no claim.

code/rust/Cargo.toml and code/rust/Cargo.lock are none. Each file is package metadata.

code/rust/tests/dag.rs is none. It checks source-index integrity and does not pin the exactness obligation.

Receipt paths: code/python/.gitkeep, code/python/replay_bqnf.py, code/python/tests/.gitkeep, code/rust/.gitkeep, code/rust/Cargo.lock, code/rust/Cargo.toml, code/rust/src/lib.rs, code/rust/tests/.gitkeep, code/rust/tests/bqnf_checker.rs, code/rust/tests/dag.rs.

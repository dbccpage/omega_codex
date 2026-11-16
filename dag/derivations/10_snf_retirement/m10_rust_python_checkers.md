# Rust and Python checkers

Milestone m10. Date read: 2026-11-16. Comparison base: b5b912bc70c2239dc96226c8404f0730475d2ff4.

The m9 port is DERIVED. This check meets the same bar: SnfRetirement.BqnfSlice is built on leanprover/lean4:v4.33.0, the axiom report for nonzero_circulation_rules_out_potential stays inside propext and Quot.sound, the Rust check exists, and the receipt binds the source hash. The node is DER-10050. No new Lean module is added. The check cites nonzero_circulation_rules_out_potential, recorded as DER-10002.

DER-10050 sits on band B-GEO and off rungs R1 through R7. It has one requires_admission edge from OWE-01. That edge is an admission edge and does not place the node on a rung. No edge leaves DER-10050, so it does not sit on a spine path.

The finite checker refuses a nonzero circulation as exact. The shared fixtures are a zero defect, a nonzero exact defect, an unfilled cycle with weights 1, 1, 1, a filled triangle with weights 1, 0, 0, and a disconnected exact graph. The disconnected fixture keeps an independent additive constant on the second component. Targeted rows also cover two parallel edges, two antiparallel edges, a one-edge loop, and a witness whose edge index or endpoint is outside the graph. Overflow is a refusal, not a wrapped value. The checker does not read faces.

The source file code/rust/src/lib.rs at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16. The source file code/rust/tests/bqnf_checker.rs at that commit has sha256 852b8352ee5ce76680213da64d90d85a2fe3d878f2fbf4ac594dc548bad0fdf6. Those two rows are bqnf.rust_exactness_checker.

code/python/replay_bqnf.py is none. The simulator replay is archived and this repo does not import Python. The file was not copied and was not run.

Empty files code/python/.gitkeep, code/python/tests/.gitkeep, code/rust/.gitkeep, and code/rust/tests/.gitkeep are none. Each holds no claim.

code/rust/Cargo.toml and code/rust/Cargo.lock are none. Each file is package metadata.

code/rust/tests/dag.rs is none. It checks source-index integrity and does not pin the exactness obligation.

OWE-3387, OWE-3388, OWE-3389, OWE-4546, OWE-4547, OWE-4548, and DER-10002 were not edited.

A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.

Receipt paths: code/python/.gitkeep, code/python/replay_bqnf.py, code/python/tests/.gitkeep, code/rust/.gitkeep, code/rust/Cargo.lock, code/rust/Cargo.toml, code/rust/src/lib.rs, code/rust/tests/.gitkeep, code/rust/tests/bqnf_checker.rs, code/rust/tests/dag.rs.

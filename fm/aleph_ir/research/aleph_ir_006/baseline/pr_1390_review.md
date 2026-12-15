# PR 1390 review note

https://github.com/dbccpage/omega_codex/pull/1390

Head before the repair: `804d56c035de4c1c3e1dfc3f700e7ed5dacf9fde`.
Repair commit: `e4afcfd7cca6c6d459a4a60961d7b9e7e8027dfb`.

The ten defects in the campaign assignment were addressed in `fm/aleph_ir/aleph_ir/production.py`:

1. The calendar stop is gone. `budget_exhausted` uses a runtime budget. The default is six hours from the start of the run.
2. `resume_reuse_decision` requires exporter, dependency, environment, and artifact digests.
3. `module_export_identity` keeps `A.«B.C»` and `A.B.C` on different filenames.
4. `verification_report` separates byte integrity, record reconstruction, kernel replay, and mathematical equivalence.
5. `archive_contract_problems` checks schema, declared count, toolchain, and authority.
6. `_save_state` replaces the checkpoint atomically. A torn file is not resumed.
7. `package_ownership` reads the lakefile and `lean-toolchain`. It does not fill in Aleph.
8. An explicit JSONL input whose size exceeds the pack cap is refused before `pack_records`.
9. `classify_shards` refuses a missing or stale selected shard.
10. `independent_process` and `independent_implementation` are different fields.

Historical receipts under `fm/aleph_ir/receipts/` were not edited. The out-of-git Ball archive cited by the PR was not opened.

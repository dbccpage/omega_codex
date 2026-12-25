# AlephPilot custody

AuthorityEffect: None. This directory is the absorbed `_ow/AlephPilot` kit. The design note is `Aleph_IR_NF.md`. The 39-file pin is `sources.json`. The frozen receipts are under `evidence/`. Three pin paths under `Aleph/Discovery/` keep their original blob IDs. Those bytes are the `source_blob` column of `fm/lean/verification/aleph_discovery_crosswalk.tsv`, not the current numbered owner files.

`evidence/results.tsv`, `evidence/adjudicated.tsv`, and `evidence/laws.tsv` match the digests in `tests/reproduction_manifest.json`. The pilot's checked Lean witnesses moved to `fm/lean/AlephIR/Pilot/Checked.lean` and `fm/lean/AlephIR/Pilot/Bridge.lean`. `evidence/checked.log` and `evidence/bridge.log` are not in this tree. The absent `bridge.log` is not a receipt of the retargeted `Bridge.lean` import. The receipt of the current import is the stdout of `fm/lean/verification/check_lean_statements.py`.

These prototype runners were not kept. The package replaced them:

| Prototype | Replacement |
| --- | --- |
| `detect.py` | `aleph_ir/detect.py` |
| `verify.py` | `aleph_ir/verify.py` |
| `Export.lean` | `fm/lean/AlephIR/ExportIR.lean` |
| `check.py`, `replay.py`, `reconcile.py`, `build_sample.py` | `aleph_ir` inventory, index, and `tests/run_regression.py` |

`README.md` is the original run note. It names those runners. They are not in this directory.

The regression default for pilot evidence is `omega_engine_one_aleph_ir/pilot/evidence`. `ALEPH_PILOT_DIR` still overrides it.

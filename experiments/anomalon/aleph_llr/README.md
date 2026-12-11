# Last-literal report audit harness

AuthorityEffect: None.

This directory records the reference and Lean audits and the import walk for the finite last-literal report modules. A hash in the receipt identifies bytes. It does not prove a theorem.

The Lean sources are:

```text
fm/lean/Aleph/0.8.1.0.2.LastLiteralReport.lean
fm/lean/Aleph/0.8.1.0.3.LastLiteralReportLaws.lean
fm/lean/Aleph/0.8.1.0.4.LastLiteralReportReadout.lean
```

`reference_sweep.py` is reference-only. It does not import Lean, call `lake`, or use `dedupL` or `fiberIdx`. Its seven mutations are candidate certificates compared with the reference pair. They are not mutations of the Lean checker.

`import_audit.py` follows explicit `import` lines from `0.8.1.0.4.LastLiteralReportReadout.lean`. A path under `fm/lean/Math` is not a Mathlib import. The walk is not a census of every Aleph file.

From the root package with Lean 4.33.0, build and run the differential audit.

```sh
lake build 'Aleph.«0.8.1.0.4.LastLiteralReportReadout»'
python3 -B experiments/anomalon/aleph_llr/differential_check.py
```

The differential audit runs `llrOfRows` and `llrCheck` in Lean against the Python oracle. It also runs alternate Lean checker implementations and records an input that exposes each changed behavior. The same command prints axioms for the explicit public declarations in the three modules.

See the [follow-up note](CODEX_FOLLOWUP.md) for flattened restriction and source binding, and the [follow-up receipt](evidence/receipt.v2.json) for exact source and evidence hashes.

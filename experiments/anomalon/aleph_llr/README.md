# Last-literal report audit harness

AuthorityEffect: None.

This directory records the reference checker and the import walk for the finite last-literal report modules. A hash in the receipt identifies bytes. It does not prove a theorem.

The Lean sources are:

```text
fm/lean/Aleph/0.8.1.0.2.LastLiteralReport.lean
fm/lean/Aleph/0.8.1.0.3.LastLiteralReportLaws.lean
fm/lean/Aleph/0.8.1.0.4.LastLiteralReportReadout.lean
```

`reference_sweep.py` is reference-only. It does not import Lean, call `lake`, or use `dedupL` or `fiberIdx`. Its seven mutations are candidate certificates compared with the reference pair. They are not mutations of the Lean checker.

`import_audit.py` follows explicit `import` lines from `0.8.1.0.4.LastLiteralReportReadout.lean`. A path under `fm/lean/Math` is not a Mathlib import. The walk is not a census of every Aleph file.

`llrCheck_iff_canonical` is the same statement as `llrCheck_exact`. `incrementalNormalize` delegates to batch normalization, and `incremental_is_batch` is `rfl`. `restrict_then_restrict` is sequential decode-and-normalize agreement. Composition through one flattened occurrence-index list is open. No wrapper here binds a certificate to a source list for a cache or receipt.

Codex follow-up is `CODEX_FOLLOWUP.md`.

# Manifest note — LGGR IV 0.2.0

Date: 2026-12-15.

`SHA256SUMS.v0.1.1` is the historical receipt copied from the active `SHA256SUMS` before the 0.2.0 edits. Its SHA-256, recorded when the copy was made, is `AFD93C3C27BE3052ACDC54DA1C56B143015FE272D7532531F33B55AADF75F10A`. That file is not overwritten by regeneration.

`lean4/axiom_report_0.1.1.txt` is the 11-report census from the 0.1.1 toolchain note (Lean 4.33.1 in that file's header). The active `lean4/axiom_report.txt` is the 15-report census from Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, dated 2026-12-15. New printed theorems: `valid_reflection_iff` (no axioms), `abs_x_formula`, `repairCost_eq_abs`, and `repair_cost_minimum` (`propext`, `Quot.sound`).

The active `SHA256SUMS` and `MANIFEST.sha256` were regenerated after the 0.2.0 edits by `scripts/regen_sha256sums.py`. They hash the deposit tree, including the historical receipt, the preserved axiom census, and this note. A hash match certifies byte identity. It does not certify a mathematical claim.

`scripts/build_deposit_zip.py` writes archive members under the constant `PUBLICATION_ID = "ANA-093-LGGR-IV"`. The prefix is not `ROOT.name`.

The PDF `lggr_iv_finite_presentations_completion_relative.pdf` was not regenerated. Its bytes remain the 0.1.1 prose. The new manifest records those unchanged bytes. The Markdown and TeX sources are version 0.2.0.

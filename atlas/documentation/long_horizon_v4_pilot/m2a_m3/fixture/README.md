# Synthetic fixture (bounded, committed)

This directory is the demo's default input so a clean checkout runs with
no fetched data. Every file under `raw/` is **synthetic and labelled as
such in its own text**; paths mirror the real-pin layout only so all demo
stages (segmentation, assertions, reconciliation, cases, link audit,
gates) execute. Fixture counts are fixture counts: they do not reproduce,
replace, or review the 526 real-pin assertion units, which stay
unreviewed.

`manifest.json` lists each fixture file with its byte count and sha256.
`demo.py` rehashes every listed file before any run, resume, or cache
reuse and refuses to proceed on mismatch. If you edit a fixture file,
regenerate its manifest entry in the same change.

Real-pin mode is opt-in via `--data-dir` (see `../M2A_M3_REPORT.md`):
a directory containing `fetch_manifest.json` and `raw/` fetched at the
pin. Nothing in this fixture is fetched-at-pin evidence.

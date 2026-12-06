# H3V7N5QF at e38945d

The [historical Genesis archive](../../) holds 1,897 files. Its root toolchain is
Lean 4.35.0. This directory holds 123 files from the Lean 4.33.1 checkout at
`e38945d146faaa2c60dcae96cb6b6c6c5123bf38`. Its [README](README.md) belongs
to that checkout. [Upstream revision](https://github.com/dbccpage/H3V7N5QF/tree/e38945d146faaa2c60dcae96cb6b6c6c5123bf38)

To locate a file from the pin, look up its relative path in the
[pin inventory](../../../../../../dag/derivations/integration/h3_completion_2026-11-15/pin_files.tsv).

- For the 1,779 `archive-match` rows, read the path under the [archive root](../../).
- For the 123 `pin-delta` rows, read it here. At 113 of those paths, the historical
  archive holds a different text. The other 10 occur only in the pin.

[SHA256SUMS.txt](SHA256SUMS.txt) records the 123 archived checkout files. Run
`sha256sum -c SHA256SUMS.txt` in this directory to verify them. Comparing these
files with upstream Git blobs gives 26 byte-identical matches and 97 matches after
converting CRLF to LF. All 1,779 archive-match files match their upstream blobs byte for byte.

Five paths belong only to the historical snapshot. They are `run_contract.md`,
`tests/test_live_round_axiom_policy.py`, and three files under
`meta/next_ten/02-relation-cross-guard/derivation/` named `cost.py`,
`evidence/cost_checks.json`, and `evidence/formal_status.json`.

The upstream change from this pin through `5f17589` adds the freeze notice.
The recovery register records ten fully accounted seeds and fifteen partial seeds.
The `meta/` material and the Python files retain their historical evidence status.
[Freeze record](../../../../../../dag/derivations/integration/h3_completion_2026-11-15/FROZEN.md) ·
[Archive gate](../../../../../../dag/derivations/integration/h3_completion_2026-11-15/ARCHIVE_GATE.md)

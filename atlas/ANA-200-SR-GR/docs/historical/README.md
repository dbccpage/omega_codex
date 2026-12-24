# Historical archive (GR090 integration)

Byte-identical archival copies staged by the GR090 integration so the
root originals can later be deleted by Jeremy's decision without
losing provenance. **Not authority**: current claims live in
`../../paper.md` (P01–P29, §12 GR090 addendum) and
`../../paper_claim_ledger.md` (O01–O08 OPEN; PO-035 R01–R04
`REQUIRES_CORRECTION`). Paths, pins, and counts inside these copies
are historical. Licenses travel with the copies (PO-035 dual
CC-BY-4.0/Apache-2.0 in `090_po035/LICENSE`; big-bang CC-BY-4.0).
**AuthorityEffect: None.** No shim points here; inbound-link checking
precedes any original-path deletion (ledger §13).

Corrections marked, copies unedited: the PO-035 copies contain the
ill-typed quotient expression `Γ_2 = d^1δ mod im(d^0)` /
`C^2(K)/im(d^0)`. It is archival only; the corrected typing
(`C^1/im(d^0)`, `d^1δ ∈ C^2`, induced map with
`ker = ker(d^1)/im(d^0) = H^1`, `im = im(d^1)`) is paper §12.4.1 /
ledger §10, and R01–R04 remain `REQUIRES_CORRECTION` with GR,
Lorentz, and halting bridges OPEN. Archive receipt: all 22 archival
copies match their crosswalk git blob SHA-1s and byte counts
(22/22). The archived `090_po035/SHA256SUMS` does **not** verify
this archive (mismatches on `README.md`, `claim_ledger.md`, and the
manuscript; 12 listed paths absent — the 11 unported code/test/
script/config files plus a `.gitignore` with no crosswalk row) —
stale/incomplete
provenance only, not a custody receipt. A separate new manifest,
`../gr090_relocated_archival_sha256sums.txt` (paths relative to
this directory), certifies the current staged bytes of this
archive only; it does not repair the original manifest or certify
deposit custody.

<!-- markdownlint-disable MD013 -->

# PO-000: candidate-to-deposit comparison

AuthorityEffect: None. Written 2026-12-30. Not a release. No manuscript, manifest, receipt, PDF or deposit was changed to produce this note.

## Result

Three texts are in play, and they do not belong to one edition.

1. **The deposit.** Zenodo v6.4, published 2026-10-05, [10.5281/zenodo.23174322](https://doi.org/10.5281/zenodo.23174322). None of the four items inventoried below appears in the deposit's description.
2. **The candidate.** v6.9.26, dated 2026-11-15, marked "republication candidate; not deposited" in `release_identity.json`. Its release ZIP was recovered from git history and is complete. It contains the signed square and hexagon and the graph-state visibility results.
3. **The working tree.** The v6.9.26 text plus the December additions. It alone contains the endpoint-resolved bridge and the optimal observable coefficient. It has no built PDF or TeX, and its manifests do not match it.

If the intended publication is v6.9.26, its files are the ones inside the recovered ZIP. If the December additions are to be published, they need a new version number and a new build. They should not be shipped under the v6.9.26 label.

## What was inspected

| Edition | How it was read | Limit |
| --- | --- | --- |
| Deposit v6.4 | The public Zenodo record page | The deposited files could not be opened. The record lists `projection_obstruction.pdf` (214.4 kB, md5 `9d6d68597355a4a27d48b4ece2024840`) and `projection_obstruction_v6.4.0.zip` (1.3 MB, md5 `194b941188a2554d243dab03bafce0dc`) |
| Candidate v6.9.26 | ZIP extracted and hashed | From git: commit `d436df913933a77929cab615e8f1d3a5b11f57b9`, path `atlas/archive/003_projection_obstruction/010_projection_obstruction/dist/projection_obstruction_v6.9.26.zip` |
| Working tree | Files hashed at the revision this note was added to | Includes the December additions |

The ZIP's SHA-256 is `35de8b1b6fc1553c078f6911c8779be4f4b27e7c15867a36a3637b4d1788b7c9`. That equals `dist/projection_obstruction_v6.9.26.zip.sha256` and the value in `dist/projection_obstruction_v6.9.26.verification.json`.

**Label warning.** The repository changelog has its own entry "v6.4 (2026-10-06)", dated one day after the deposit. It says that no deposit is implied and describes thermodynamic-limit results. The deposit's description says that it states no thermodynamic-limit theorem. The repository's v6.4 and the deposited v6.4 are therefore apparently different texts. Only the deposited files can settle this.

**Missing pointer.** `paper.md` gives the concept DOI `10.5281/zenodo.18896776` and the preceding version DOI `10.5281/zenodo.21752743`. It does not mention `23174322`. That line needs correcting in the next edition.

## Inventory

| Item | Place in the manuscript | Deposit v6.4 | ZIP v6.9.26 | Working tree | Ledger rows | Receipt or check |
| --- | --- | --- | --- | --- | --- | --- |
| Signed square and hexagon | §6.6.1 | Not in the description | Yes | Yes | V6926-SIGNED-CYCLE-ONSET, V6926-EXACT-RING-CONTROLS | `docs/republication_evidence/signed_cut_receipt.json`; `lean4/SignedCutCycle.lean` for sign-product bookkeeping only |
| Graph-state visibility | §7.8, §7.8.1, Theorem 7.12 | Not in the description | Yes | Yes | V68-PHYSICAL | `docs/republication_evidence/graph_state_timing_receipt.json` |
| Endpoint-resolved bridge | §5.10.4 | No, dated 2026-12-15 | No | Yes | Section "Endpoint-resolved bridge" | `code/tests/test_endpoint_visibility.py`; `lean4/EndpointVisibility.lean`; `lean4/IncidentNormBridge.lean` |
| Optimal observable coefficient | §5.10.5, Theorem 5.10.C | No, dated 2026-12-15 | No | Yes | Q-DUAL, Q-WITNESS, Q-SAT, Q-PATH | `code/tests/test_optimal_observable.py`; no Lean declaration for the duality |

"Not in the description" is weaker than "not in the deposited paper".

## Files that belong together

### v6.9.26, as built

All of these are inside the ZIP. The first eight hex digits are shown; the full values are in the ZIP's own `MANIFEST.sha256`.

| Role | File in the ZIP | SHA-256 | Same file in the working tree? |
| --- | --- | --- | --- |
| Manuscript | `projection_obstruction.md` | `b8db1115` | No. `paper.md` is `d465c62f` |
| Built paper | `projection_obstruction.pdf` | `cd57dced` | Absent |
| TeX | `projection_obstruction.tex` | `02d45fcd` | Absent |
| Claim ledger | `projection_obstruction_claim_ledger.md` | `4c598496` | No. `paper_claim_ledger.md` is `ab7acae6` |
| Claim ledger, YAML | `projection_obstruction_claim_ledger.yaml` | `fc2a5296` | No. `paper_claim_ledger.yaml` is `d61d8b54` |
| Short paper, source | `docs/physical_review_a/manuscript.md` | `f8393e54` | No, `55951abc` |
| Short paper, TeX | `docs/physical_review_a/manuscript.tex` | `08904780` | No, `9829f52d` |
| Short paper, PDF | `docs/physical_review_a/manuscript.pdf` | `1b69c1b0` | Yes |
| Figure and its data | `docs/physical_review_a/cycle_comparison.pdf`, `.csv` | `6c40c40d`, `fdfbae17` | Yes |
| Signed-cut receipt | `docs/republication_evidence/signed_cut_receipt.json` | `0ad0bde2` | Yes |
| Graph-state receipt | `docs/republication_evidence/graph_state_timing_receipt.json` | `3c5873d3` | Yes |
| Lean bookkeeping lemma | `lean4/SignedCutCycle.lean` | `4e59b808` | No, `cc2bc8d8` |

### Working tree

The working tree is not a release set. Two mismatches matter most.

- `docs/physical_review_a/manuscript.pdf` was built from the v6.9.26 source. The Markdown and TeX beside it have since changed, for example by the $K_{2,3}$ table. That PDF does not show the current short paper.
- `MANIFEST.sha256` and `SHA256SUMS` describe an earlier state. Of the entries in `MANIFEST.sha256`, 204 match, 36 differ and 2 are missing. For `SHA256SUMS` the counts are 204, 37 and 2. The two missing files are the PDF and TeX. These counts predate this note, and the manifests were left unchanged as historical evidence.

## Before a new edition is deposited

1. Choose the edition. Either deposit the v6.9.26 ZIP unchanged, or give the working tree a new version number.
2. For a new version, rebuild the TeX and PDF of the paper and of the short paper from the current sources, then regenerate both manifests and the ZIP.
3. Replay the four receipts or checks in the inventory against that build and record the revision.
4. Name `23174322` as the preceding deposit in the version line.
5. Open the deposited v6.4 files once, and record how they differ from the repository's v6.4 entry.
6. Keep the v6.4 deposit, the v6.9.26 ZIP and its verification record as they are.

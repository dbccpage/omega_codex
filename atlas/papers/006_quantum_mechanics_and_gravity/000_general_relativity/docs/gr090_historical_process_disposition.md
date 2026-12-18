# GR090 historical/process disposition

Companion to `docs/gr090_source_crosswalk.md` (per-file classes) and
paper §12.3. **AuthorityEffect: None.** Nothing here is current-status
authority: the canonical layer is `paper.md` (P01–P29) +
`paper_claim_ledger.md` (including §10 PO-035 R01–R04 at
`REQUIRES_CORRECTION` and O01–O08 OPEN). Historical documents are
retained because corrections, provenance, and retired inferences are
evidence; a historical finding already corrected in the canonical
layer is not relabeled a present defect, and a historical count or
path is not inherited as current.

## Process documents → `docs/historical/` (archival copies staged)

| Document | What it is | Why retained / fence |
|---|---|---|
| `GR_REVIEW_2026-11-26.md` | Adversarial prose review of earlier GR material | Decisive corrections (linearized scalar Bianchi closure fails; spectral-sequence repair reading invalid) and retire/keep-open list; superseded where paper/ledger now state P09/P20/P21. |
| `SOURCE_TRIAGE_2026-11-28.md` | Source-first triage of 11 external source paths | Direct/indirect/out-of-scope map, TFQ-1135/1136/1137 errata; branch/base pins historical, inventoried trees not fetched in this slice. |
| `panep_math_phys_review.md` | Multi-lens audit of then-`experiments/general_relativity/` | KWIK/KWIO findings about that tree; paths stale, counts REPORTED not rerun. |
| `gr_py_refactor.md` | Python refactor/testing/architecture blueprint (design-only) | Baseline for the layout `code/python/` now largely realizes; tester receipts REPORTED. |
| `progressive_prompt_sequences.md` | Dispatch protocol, 10 prompt sequences | Process artifact with no claims of its own; AuthorityEffect: None ceiling and holds-on-terms discipline are the retained content. |
| `salvage_assessment_20260802.md` | Salvage map for constraint-closure Paper 010 | Class A safe / B analogy / C quarantined split; self-falsification diagnostics; phase-closure erratum. Class C (SM derivation/charges/generations) stays quarantined. |

## Substantive superseded papers → integrated + archival copy

`constraint_closure_and_the_l1structure_of_physical_law.md`,
`big_bang_and_the_gtoc_universe.md`,
`scaling_limits_on_l1_causal_lattice.md`,
`spectral_sequences_growth_filtration.md`, `REGGE_WALK.md`, and
`regge_wall_alpha_conjecture.md` are classified **integrated**: their
retained finite content already lives in P01–P29 / ledger §4 at the
statuses paper §12.3 records (including RETIRED AS STATED for the
regge-wall flat-wall mechanism and 137 numerics, OPEN for continuum
and cosmological readings, REPORTED for Regge-walk replay), and the
new finite mechanisms are ledger §11. Byte-identical archival copies
under `docs/historical/` preserve provenance if Jeremy later deletes
the root originals.

## PO-035 package → integrated rows, docs provenance, unported code

Manuscript and both claim ledgers are **integrated** at
`REQUIRES_CORRECTION` (paper §12.2, ledger §10) with archival copies in
`docs/historical/090_po035/`; README, LICENSE, `SHA256SUMS`, and
`release_identity.json` are **docs** provenance in the same folder
(dual CC-BY-4.0/Apache-2.0 license; `pyproject.toml` declares only
Apache-2.0 — reconcile before reuse). The float code, tests, scripts,
`pyproject.toml`, and `verify_deposit.py` are **unported**: not
merged, not rerun, not deleted. Exact finite mechanisms beside them
(Slice B) do not discharge R01–R04.

## Earlier ledgers and derived index

The three earlier claim ledgers are **docs** (migrated in ledger §4;
archival copies staged). `llm.txt` is **unported** derived index:
delete or regenerate later, never hand-maintain as authority. Base
`README.md` and `.gitignore` are unported/retained; the README map
update is separate. `docs/null_cone_*.md` already live in `docs/` and
are untouched: an external-paper audit with its own claim IDs, not
GR-estate claims, and its replay pointers reach out-of-scope trees.

## Deletion rule

No deletion is staged. Ledger §13 lists candidates in safety order;
each requires Jeremy's explicit word. No forwarding shim replaces any
moved or deleted document.

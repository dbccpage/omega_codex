# ANA-006 005 — completion pass report (2026-12-27)

**Base:** live main `6b30962e19e0fd469bd3244c7c9be15baca02255` (#1732).
**Pins:** Jeremy's `c2c96ea0` (experiments) and `d3ed5710` (atlas folder)
verified file-by-file against live main — both trees blob-identical at
the pins and at live main. **No divergence.**
**Staged (not pushed):** `~/workspace/ana006_005/stage/` — 5 repo paths:
paper.md, paper_claim_ledger.md, COVERAGE_LEDGER.md, DELETION_LEDGER.md,
REPORT.md (this file), all under
`atlas/ANA-006-COGOPS/005_what_a_claim_about_intelligence_has_to_carry/`.

## Paper completion verdict: ATTEMPTED, with named gaps — not completable from the repo

§§1–6 and Appendix A were already complete (assembled 2026-12-25) and are
re-verified here. The closing movement — §§7, 8, 8A, 9, the 220 paper
"What must travel with a claim about intelligence?" — is **absent from
both trees** and was not reconstructed. A negative search at base
`6b30962e` covered both trees under every edition name (220 paper,
`htc_circulation_and_purpose.md`, `htc_circulation_supplied_notes.md`,
`htc_rubric.md`, the circulation audit directory, the P-numbered
ledger): only references to the missing items occur. Also still missing:
the P-ledger entries cited in the text (P-03, P-10–P-18, P-30, P-31,
P-41, P-50) beyond what the package ledger retargets. Partial cover that
already exists and is already cited in the paper: `docs/first_draft.md`
§§7–9 (the draft's own closing movement, different titles) and the scope
collector's retained receipts. Closing the gap requires the 220 paper's
text from wherever the November 30 edition was assembled — outside this
repository, per all in-repo evidence.

What this pass completed in the paper: (1) repaired all 26 relative
links — 23 pointed at a `sources/` layout and 3 at a ledger filename
that do not exist in this folder; all now resolve to `docs/…` /
`paper_claim_ledger.md` inside the package (verified mechanically
against the tree); (2) version 0.1.0 → 0.1.1; (3) a dated apparatus
paragraph in the Editorial status section recording this pass. No source
text was altered.

## Ledger update summary

`paper_claim_ledger.md`: header re-based to `6b30962e` with the
`sources/`→`docs/` layout note; L1–L3 and L11–L13 carry 2026-12-27
re-verification sentences (both replays rerun at the current head —
codegolf `reproduce.py` exit 0, regenerated `results.json` byte-identical
to packaged, 53/17/26 and 92.264678/87.532886 reproduced, Life
countermodel 99 vs 100 at width 100; urban `illustrate.py` exit 0,
`math_checks.json` differing from packaged only in the recorded SymPy
version 1.12 vs 1.13.1); §5 M1–M6 annotated as re-searched and still
absent; new §6 entries N1–N5 (fragment containment 115/115 paragraphs,
30/30 byte-identical carried files, negative search, disposition,
code census). No pre-existing claim was dropped, renumbered, or promoted.

## Censuses

- experiments/005: **115 files, 1,582,194 B** — 30 carried byte-identical
  into atlas `docs/`, 4 assembled into the paper, 81 held (below).
- atlas 005: **35 files, 1,106,450 B** — the 30 `docs/` sources plus
  paper.md, paper_claim_ledger.md, paper_change_log.md, and two empty
  reference maps (lean/rust, 0 bytes each).
- Full per-file census with roles: `COVERAGE_LEDGER.md` (150 files,
  each exactly once).

## Code census

No Lean and no Rust in either tree. Executable code is Python:
`docs/codegolf_audit/reproduce.py` and `docs/urban_audit/illustrate.py`
(both run this pass), one supplied Python 2 contest entry
(`astra_life.py2.txt`, not executed — as the ledger already records),
and held scripts under `verification_logs/` and `supplied_packet/`
(not run; not cited by the paper). The empty
`paper_lean_reference_map.yaml` / `paper_rust_reference_map.yaml` stay
empty and are now explained in ledger entry N5.

## Deletions (ledgered, NOT executed)

`DELETION_LEDGER.md`: **34 deletable** (30 byte-identical survivors in
`docs/` + 4 assembled fragments; base blob SHAs, abort-if-differ).
**81 held**: 74 `verification_logs/`, 5 `supplied_packet/`, the
2026-10-23 release note, `return_to_chatgpt.md`. Spot-reads confirm
they are deposit-verification and review records for *other* papers
(the_symbol_game Paper 001 contextual prediction; RSI A/B and PO
packages; Papers 002/004–008) — a grep confirms zero Hotz/code-golf
content in `verification_logs/` and `supplied_packet/`. Their content
is preserved nowhere in this package, so under the custody rule no
deletion is claimed; whether copies exist in dbccpage/the_symbol_game
was not checked. **The parent PR must not merge until the 34 deletions
are applied.**

## Fences

- `paper_change_log.md` left byte-identical: it is the 2026-12-25
  assembly's own record (its `../` links describe the old layout);
  rewriting it would falsify the record. Its statements about the
  branch layout are historical.
- PDFs/PNG/SVG were censused by blob identity only, not text-extracted;
  the Kaczynski paragraph checks remain the ledger's L16 text checks
  from the assembly pass.
- The collectors and supplied notes in `docs/` were read at heading/
  register level plus the sections the ledger cites; their claim-level
  content is carried by ledger entries L1–L19, whose statuses were not
  changed except by the two reruns above.

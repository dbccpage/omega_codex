# Paper 005: What a claim about intelligence has to carry

The November 30, 2026 reading of George Hotz's “AI is Now Smarter than Me”
and the tradition it joins (Butler 1863, Good 1965, Vinge, Yudkowsky,
Urban 2015, Bostrom 2014, Kaczynski 1995), assembled into a single paper
from the fragments preserved in
[`experiments/005_rsi_singularity_unabomber`](../../../experiments/005_rsi_singularity_unabomber).

- [The monograph](what_a_claim_about_intelligence_has_to_carry_monograph.md) — §§1–6 verbatim from the three surviving fragments, an editorial section recording the missing closing movement, and the companion RSI working paper as Appendix A.
- [The claim ledger](what_a_claim_about_intelligence_has_to_carry_claim_ledger.md) — the load-bearing claims of §§1–6 and the appendix, each with its terms, one boundary check, what it does not establish, and an evidence pointer labelled recomputed / supplied / unchecked. The missing movement's claims are listed as MISSING FROM REPOSITORY.
- [Reading guide](reading_guide.md)
- [Change log](what_a_claim_about_intelligence_has_to_carry_change_log.md) — the assembly record: source census, per-file disposition for all 115 experiment files, the link-repair list, the missing-material list, and the verification receipts.
- [`sources/`](sources/) — byte-identical copies of the manuscript's evidence base: the link inventory, the four HTC collectors and their supplied-notes companions, the literary first draft, the edition map, the import manifest, the two third-party PDFs, and the three audit directories. SHA-256 of every copy was verified against the experiment folder (see the change log).

## What the paper establishes on its terms

On the pinned 96-cell code-golf table, the model entry is shorter in 53
cells, ties in 17, and is longer in 26 — a real result under the contest's
byte-count rule, whose human side is an archive's best entry per cell. The
paper separates that result from the claims stacked on it: a Hutter Prize
slogan that drops the prize's own recovery contract, a course claim that
remains testimony because the judge and submissions were never produced,
Good's explosion as a substitution inside a definition, a doubling clock
whose convergence depends on an unstated work rule, a coordinate sketch
that cannot carry a ratio, and Kaczynski's fork read paragraph by
paragraph against the post that unknowingly rhymes with it. Six recurring
permissions — the total ranking, the optional law, the opacity license,
the two-door trap, the street as evidence, the institution that cannot
bind — name how a benchmark is made to feel like a revelation.

The closing movement of the November 30 edition (§§7, 8, 8A and 9, “What
must travel with a claim about intelligence?”) is not in the repository.
Neither is the P-numbered claim ledger the fragments cite. This package
records both absences and reconstructs neither.

## Replay the audits

Both runnable audits were replayed from this package's `sources/` copies
on 2026-12-25, in disposable directories, and passed as recorded in the
change log. To replay them yourself, copy the audit directory somewhere
disposable (both scripts write next to themselves) and run:

```sh
python3 -B sources/codegolf_audit/reproduce.py
python3 -B sources/urban_audit/illustrate.py   # needs NumPy, SymPy, Matplotlib
```

`reproduce.py` in its default mode is offline: it recalculates the frozen
96-cell arithmetic and the Python 3 model of the Life entry from the
packaged data, and reports `upstream_bytes_and_extract_verified: false`.
The `--verify-upstream` mode named in §1 of the monograph additionally
checks the published upstream bytes and was not run in this assembly.
`illustrate.py` regenerates the coordinate-change figures and
`math_checks.json` beside itself. Neither replay executes the original
Python 2 contest submission; the code-golf audit's own `verification.json`
(PASS, 2026-11-30) records that scope.

## Custody and provenance

The source is the experiment folder at base commit
`795509558df07db8b6c81b45d4a8e40039e436e1`. That folder is not modified or
deleted by this package; the `sources/` copies are byte-identical
(sha256-verified, 30/30). The edition's own custody record — 36 working
files and two separately supplied PDFs at import, with the hash history
the edition map describes — is preserved in
[`sources/edition.md`](sources/edition.md) and
[`sources/import_manifest.json`](sources/import_manifest.json).

Excluded from the package, with reasons in the change log:
`return_to_chatgpt.md` (a review of a different paper series),
`2026_10_23_numerical_completion_and_projection_release.md`,
`verification_logs/` (74 files), and `supplied_packet/` (5 files) — the
last three are receipts and review material for the COGOPS 000/001
deposits, not for this paper.

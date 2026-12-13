# Verification receipt — piece 1 (current head)

Base: `main` `cf80c893245e0de65906f4d519d406d766444569`
(re-verified by `list_commits` at start). Additive under
`fm/lean/Aleph/Discovery/Cogops/` only. AuthorityEffect: None.

## Run and passed

- Lean: `lean RefineOrCreate.lean` under **Lean 4.35.0**
  (x86_64-unknown-linux-gnu, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), exit 0, no warnings.
  19 theorems + 5 definitions, Init-only, no Mathlib, no
  `sorry`/`admit`. Axioms audit (`#print axioms`, in-file):
  16 declarations axiom-free; 3 depend on `propext` only
  (`separation_at_pair_not_adequate`, `postprocess_cannot_resolve`,
  `witness_postprocess_fails`); no `Classical.choice` —
  decidability priced as explicit `DecidableEq` hypotheses.
  Evidence class: kernel-checked theorems.
- Python: `python3 controls_refine_or_create.py` under
  **Python 3.12.3**, exit 0, `ALL CHECKS PASSED`.
  5,806 exact checks by evidence class: 5,794 finite-exhaustive
  (all report/demand/response functions on carriers 2–3, carrier-
  change embeddings 2→3), 9 executable-witness (248 marginals/
  parity/split implemented from supports, positive detection,
  refused near-misses), 3 arithmetic-sanity (response census
  resolve-only 4 / create-only 4 / both 4 / neither 0; exact
  Fraction price split). No floats anywhere.
- Ledger accounting: 144 rows, 67 distinct sources = 58 dirs +
  9 top-level files; counts recomputed from the TSV at generation.

## Not run / owed

- `lake build`, Aleph import-boundary, and compilation against the
  estate: not run (standalone Init-only check; restated shapes).
- Manuscript Lean/Python estates (010–110, 221–246 checks, Rust
  checks): not rerun; all their numbers are supplied in the ledger.
  Vendored Mathlib (020/040) absent from repo (LFS).
- Bodies of 120–247 + 8 unnumbered dirs: unfetched (GitHub 429 hard
  stop in two inventory slices; a third slice's transient 429 was
  retried by that worker and is disclosed in the ledger fences).
  248 read from local size-matched copy, not GitHub-fetched.
- `DeclarationOwners.tsv`, G4 warrant/handoff owner files,
  `LggrVIII` statements, CriterionLE-on-main: unfetched/unverified.
- No PR checks/CI observed at receipt time; merge is Jeremy's.

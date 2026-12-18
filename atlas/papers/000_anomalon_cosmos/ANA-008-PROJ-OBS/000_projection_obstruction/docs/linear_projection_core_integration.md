# Slice A integration note (coordinator)

Staged files (mirror repo paths under
`atlas/papers/000_anomalon_cosmos/ANA-008-PROJ-OBS/000_projection_obstruction/`):

- `lean4/LinearProjectionCore.lean` — new module, Init-only. Existing
  `lean4/` mixes Mathlib modules (e.g. `ProjectionBounds.lean`) and Std
  modules (e.g. `LocalityBridge.lean` per ledger EP-LOC); this module
  imports nothing, so it cannot break either. Not added to any lakefile /
  census / manifest — coordinator decides registration
  (`projection_axiom_census.json`, `MANIFEST.sha256`, `SHA256SUMS` not
  regenerated).
- `code/linear_projection_core.py` + `code/tests/test_linear_projection_core.py`
  — new exact checker; no existing file modified.
- `docs/linear_projection_core_section.md` / `.tex` — manuscript section
  snippets for insertion (suggested after §2 or as Appendix LPC). Whole
  manuscript NOT overwritten. TeX snippet assumes theorem-like
  environments; check preamble before inserting.
- `projection_obstruction_claim_ledger_linear_core_addendum.md` — LPC-1..8
  + LPC-EXT rows to merge into md/yaml ledgers.
- `docs/linear_projection_core_adversarial.md` — proposer/adversary/decider.

Repo state read (sequential, throttled, no 429): directory listing,
`projection_obstruction_claim_ledger.md`, `projection_obstruction.md`
(PO-000 v6.9.26), `lean4/` and `code/` listings,
`lean4/ProjectionBounds.lean` head. External `fm/lean/External` listings
not fetched (not needed for core math; LPC-EXT fence). ANA-666 joint law
cited from local mirror `~/workspace/ana666_final` (grep only, not
recompiled).

Verify:
```
lean4:  ~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean lean4/LinearProjectionCore.lean
        # exit 0; #print axioms: none / propext only (partial_descends_iff);
        # analytic norm/bound/sharpness/repeated/tensor facts are written+exact, not Lean
code:   python3 code/linear_projection_core.py
        # linear_projection_core: all 710 exact checks passed (no vacuous/slack)
        python3 code/tests/test_linear_projection_core.py   # OK (direct file run;
        # `python3 -m unittest code.tests...` needs package init, not added)
```

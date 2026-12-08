# OP-18 — Day-2 Subcolour Refinement (implemented)

Closes upstream claim `OP-18` (`OPEN` in
`experiments/pfp/operads/paper_claim_ledger.md`), per the Day-2
spec in `docs/02_roadmap_v0_to_v1rc.md`.

## Deliverables

- `code/pfp_operads/subcolours.py` — strict `Base.sub` port
  parser (`OI2_PORT`), refinement checker (`OI5_REFINES`), and
  the 5-axis lifecycle facet check (`Declaration`,
  `SchemaBinding`, `ExecutorBinding`, `Validation`, `Terms`).
  The 8 settled subcolours are exactly the upstream
  `SETTLED_SUBCOLOURS` (`Audit.hype_hits`, `Audit.layout_findings`,
  `Audit.lint_diff`, `Audit.sfh_findings`, `Audit.shadow_violations`,
  `Audit.verdict`, `Code.purged`, `Ledger.source_hashes`).
- `code/tests/test_subcolours_op18.py` — 12 tests.
- `code/tests/parity_vectors_op18.json` — 10 parity cases,
  including the swap falsifier.
- `lean4/Subcolours.lean` — Init-only Lean erasure theorems:
  erasure preserves the base, erasure collapses the swap
  (`erase Audit.hype_hits = erase Audit.verdict`), and the
  swapped subcolours are distinct, so the check must compare
  the subcolour, not its erasure.

## Falsifier (Day-2 exit check)

Swapping two distinct subcolours of the same base colour fails
with `COLOUR_MISMATCH` (`OI5_REFINES`) in Python — see
`test_swap_falsifier` and parity case `op18-swap-falsifier`.
The Rust side of the falsifier is still open: the same
`parity_vectors_op18.json` is the shared fixture for it.

## Verification

```sh
python3 -m unittest discover -s code/tests -t. -k op18   # from repo root, once landed
lean experiments/pfp/operads/lean4/Subcolours.lean        # Lean 4.33.0, Init only
```

AuthorityEffect: None.

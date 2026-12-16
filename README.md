# Relativity absorb stage — pin abc966fa, AuthorityEffect: None

Staged package, preserving repo paths under `fm/lean/`. **Not pushed.**
No forwarding shims anywhere (no-shims rule): importers rewired to
canonical owners, Sciences originals ledgered as deletion-owed in
`MIGRATION_LEDGER.md`. Owner recovery and per-file verdicts in
`CROSSWALK.md`.

## Contents

- `fm/lean/Aleph/Sciences/Relativity/` — 4 core-only ports
  (CosmologicalCouplingReplay 12 thms, FieldEquationConstraintReplay 10,
  LossLedgerAssociativity 10, GravityProxyVsReggeSum 10; 42/42 theorems,
  0 fenced).
- `fm/lean/Aleph/Sciences.lean` — aggregate +4 imports (58→62).
- `fm/lean/Aleph/AlephExternal/` — 5 Mathlib-bound ℝ/ℂ files, verbatim
  statements, build-fenced (see ledger).
- 6 consumer rewires + `fm/lean/lakefile.toml` shim-lib removal.
- `controls/controls.py` — exact-rational controls.

## Receipts

Standalone builds (assembled closure in /tmp, module path
`Aleph.Sciences.Relativity.*`, annex FiniteQFTAndGravity built first for
GravityProxyVsReggeSum; `lean -R . -o <mod>.olean <mod>.lean`,
LEAN_PATH set to the assembled root):

- Lean 4.33.0 (`~/.elan/toolchains/leanprover--lean4---v4.33.0`):
  all 4 ported modules PASS, no errors/warnings.
- Lean 4.35.0 (`~/.elan/toolchains/leanprover--lean4---v4.35.0`):
  all 4 ported modules PASS, no errors/warnings.
- Joint co-import: annex 7 + ported 4 in one file, both toolchains —
  see audit counts below. This is an assembled closure, not the exact
  repo tree; `lake build Aleph` on the exact tree was not run (no
  checkout) and remains owed at landing.
- Axiom audit: `#print axioms` for all 42 ported theorems, both
  toolchains — counts below. No `sorryAx` anywhere.
- Import boundary: `grep -rn "import Mathlib"` over staged
  `Aleph/Sciences/` + `Aleph/Sciences.lean` is clean (exit 1).
  Token grep: no `sorry`/`admit`/`axiom`/`native_decide`/`Float` in
  ported code (doc prose and the `naiveFloatAdmitted` Bool field only).
- Statement preservation: script diff of declaration headers original
  vs ported identical modulo ℚ→Rat; added declarations are private
  helpers only (`sqPosOfNeZero`, `sqNonnegCore`, `chooseCore`).
  AlephExternal bodies byte-identical to originals except banner and,
  for GaugeBlackHoleRegularityObstructions, the two qualified imports.
- Aggregate/lakefile/consumer diffs verified line-exact against pin
  bodies (aggregate +4 import lines + header; lakefile −2 shim libs;
  consumers 1 line each).

- Joint co-import + axiom audit (annex 7 built first, then one file
  importing annex 7 + ported 4 with `#print axioms` ×42): PASS both
  toolchains, identical results — 42/42 theorems audited exactly once:
  7 axiom-free, 2 on [propext, Quot.sound], 33 on
  [propext, Classical.choice, Quot.sound], 0 sorryAx. (Classical.choice
  enters via core `grind`/`Rat` lemmas, not via any added axiom.)

## Controls (evidence class stated)

`controls/controls.py`: 32 exact-`Fraction` checks reimplementing the
ported definitions independently (cosmological action replay, DeWitt
kinetic modes, chooseCore vs `math.comb` for n<14, simplex/Euler counts,
ulp absorption associativity witness + dyadic coincidence, Cayley-Menger
areas, sub-cutoff fence, defect bound, quaternion norm, GR 2× Newton).
Evidence class: arithmetic sanity check / executable construction
witness — not kernel-checked, not finite-exhaustive over the theorem
domains. Result: 32/32 pass; `--mutant` (expected action 8→9) fails
exactly `cosmo.act`, exit 1, so the control can fail.

## Fences

- 5 AlephExternal files NOT built (fm/lean has no Mathlib require;
  AlephExternal unrooted). Rooting proposal + drift risk in
  MIGRATION_LEDGER.md.
- Deletions owed (16 Sciences originals + PatchInterval shell candidate
  + atlas duplicates decision + stale lakefile roots): ledger.
- Full Aleph-closure duplicate census and exact-tree aggregate build
  owed; sampled namesakes are leads only (CROSSWALK.md).

# ANA-051 reconstructed kernel — build receipt

- Date (UTC): 2026-12-18T06:17:51Z
- HEAD: `bd621d9fe3023727d64cddd5208737766ae5583d` (source: EXPECTED_HEAD (git HEAD not resolvable here))
- Toolchain: `/home/hatch/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean`
- Toolchain version: `Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)` (pinned v4.33.0, verified)
- Source dir: `/home/hatch/workspace/pr1508_closure/stage/atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean/reconstructed`
- Build dir: isolated temp dir (removed on exit unless KEEP_BUILD=1);
  only the explicit modules below plus RegressionControls.lean were copied into it;
  LEAN_PATH pointed only at the temp dir, so no historical module
  elsewhere in the repo could be resolved. No .olean in source dir
  (checked before and after); .olean files exist only in the temp dir.
- Allowed axioms: propext Classical.choice Quot.sound (anything else, incl. sorryAx, fails)

## Module build (explicit dependency order)

| # | module | imports | exit | seconds |
|---|--------|---------|------|---------|
| 1 | DiscreteStructures | (none) | 0 | 1 |
| 2 | PFP | (none) | 0 | 2 |
| 3 | Recovered | (none) | 0 | 7 |
| 4 | RecoveredMechanisms | (none) | 0 | 3 |
| 5 | SymbolGame | DiscreteStructures | 0 | 7 |
| 6 | GrammarRewriting | SymbolGame | 0 | 2 |
| 7 | ProjectionFidelity | GrammarRewriting | 0 | 2 |
| 8 | NormalForms | DiscreteStructures | 0 | 1 |
| 9 | OmegaEngine | PFP,DiscreteStructures | 0 | 3 |
| 10 | Frontier | GrammarRewriting,ProjectionFidelity,OmegaEngine,PFP,NormalForms | 0 | 1 |
| 11 | Examples | Frontier | 0 | 1 |

## Regression controls

- `RegressionControls.lean` exit: 0 (2s; #guard + example controls C1-C12)

## Axiom audit (exhaustive over kernel theorem declarations)

- Generated `AxiomAudit.lean` (#print axioms per public theorem) exit: 0 (0s)
- Theorem declarations audited: 426 (425 public via AxiomAudit.lean, 1 private in-module)
- Per module: DiscreteStructures 32, PFP 55, Recovered 116, RecoveredMechanisms 64, SymbolGame 27, GrammarRewriting 22, ProjectionFidelity 26, NormalForms 25, OmegaEngine 37, Frontier 22, Examples 0
- No axioms: 171; with axioms: 255
- Depends on Classical.choice: 23 theorems
- Depends on Quot.sound: 133 theorems
- Depends on propext: 248 theorems
- Axiom set [Quot.sound]: 4 theorems
- Axiom set [propext]: 121 theorems
- Axiom set [Classical.choice, Quot.sound]: 3 theorems
- Axiom set [propext, Classical.choice]: 1 theorems
- Axiom set [propext, Quot.sound]: 107 theorems
- Axiom set [propext, Classical.choice, Quot.sound]: 19 theorems
- sorryAx: absent (checked); every axiom is in the allowed set

## Result

PASS — all 11 kernel modules, regression controls, and the
exhaustive axiom audit succeeded under pinned Lean v4.33.0.

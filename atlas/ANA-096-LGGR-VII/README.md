# LGGR VII: Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition

**AuthorityEffect: None.**

Volume VII of the *Local Green, Global Red* series synthesizes finite report-fiber descent, signed witness composition, exact $\ell^1$ cochain repair and retraction reflection, observer-fiber scalar minimax error floors under evidence-preserving recursion, and positive-extension / contextual-fraction projection residuals.

## Contents

- [`lggr_vii_projection_residuals_and_witness_composition.md`](lggr_vii_projection_residuals_and_witness_composition.md) — Main manuscript.
- [`lggr_vii_projection_residuals_and_witness_composition_claim_ledger.md`](lggr_vii_projection_residuals_and_witness_composition_claim_ledger.md) — Typed claim ledger (`C-01` through `C-14`).
- [`lggr_vii_projection_residuals_and_witness_composition_change_log.md`](lggr_vii_projection_residuals_and_witness_composition_change_log.md) — Release change log.
- [`code/lggr_vii_core.py`](code/lggr_vii_core.py) & [`code/tests/test_lggr_vii_core.py`](code/tests/test_lggr_vii_core.py) — Exact rational Python derivations and unit tests.
- [`lean4/LggrVII.lean`](lean4/LggrVII.lean) & [`lean4/CheckAxioms.lean`](lean4/CheckAxioms.lean) — Lean 4 (`v4.35.0`) formalization and axiom audit.

## Reproduction

```console
python -m unittest discover -s code/tests -v
cd lean4 && lake build
```

## Anomalon integration (2026-12-15)

The root `lggr` Python application API was retired (see `dag/derivations/lggr/12_python_retirement/source_inventory.json` at the repository root). The local tests now run without that historical import. C-01–C-11 retain their Lean evidence, not a fresh Python bridge replay. The deposited C-14 Lean theorem checks arithmetic of supplied optima; the canonical `CfNegativeMassFixtures.lean` proves rational packing and negative-mass optimality. The companion independently checks the copied scaled primal and dual vectors against the constructed tables. No fresh Lean build is claimed by this integration note.

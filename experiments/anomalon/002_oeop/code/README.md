# Workflows, Agents, Skills (WAS), Multicategories & Operads Computational Tools

**AuthorityEffect:** None.

This package contains diagnostic, verification, and simulation engines for WAS, Multicategories, and Coloured Operads across Levels 00–09.

## Modules

- `oeop_parity_bridge.py`: Executable Python parity bridge connecting OEOP to `experiments/pfp/operads/code/pfp_operads/` and `experiments/anomalon/operads/contracts.py`:
  - Closed `C_10` colour universe (`OEOP_C10_COLOURS`)
  - Settled 8 `OP-18` subcolours (`OEOP_SETTLED_SUBCOLOURS`), erasure, and swap falsifier
  - 5-axis `LifecycleFacets` with `TermsFacet` (`Unheld` / `Held` / `Retired`)
  - 8-letter `DdcOp` trace validator (`E, R, C, I, Λ, D, M, T`, rejecting `"CP"`)
  - `OeopImmuneScreenAdapter` implementing `ImmuneScreenPort` (`AllowDiagnostic` / `Quarantine` / `TWO_SIGNAL_COLLAPSE`)
  - `OeopParityReceipt` with `Terms` (`holds_on`, `supplies_terms`), `AuthorityEffect: None`, and zero-float exact rational thresholds

## Running Tests

Execute targeted tests using Python 3.12 from the repository root:

```bash
py -3.12 -m pytest experiments/anomalon/002_oeop/code/tests/test_oeop_parity.py -v --basetemp=.pytest_tmp_oeop
```

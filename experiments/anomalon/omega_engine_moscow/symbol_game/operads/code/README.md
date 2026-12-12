# `pfp_operads` (Python v0.0)

**AuthorityEffect:** None.

Pure Python 3.12 stdlib, zero-float (`fractions.Fraction` + `int` only) implementation of the v0.0 coloured planar polarized operad kernel, paired with cross-language test vectors (`tests/parity_vectors.json`) consumed by both Python and Rust tests.

## Replay commands

Run from the repository root (`omega_codex`):

```powershell
# Run full falsifying unittest suite (includes zero-float AST gate and parity vector check)
py -3.12 -m unittest discover -s experiments/pfp/operads/code/tests -v

# Run CLI commands
$env:PYTHONPATH = "experiments/pfp/operads/code"
py -3.12 -m pfp_operads resolve --inputs Code,State --goal Receipt
py -3.12 -m pfp_operads check-treg --false-positives 3 --total-suppressions 5
py -3.12 -m pfp_operads emit-receipt --inputs Code,State --goal Receipt
py -3.12 -m pfp_operads parity-dump --out experiments/pfp/operads/code/tests/parity_vectors.json
```

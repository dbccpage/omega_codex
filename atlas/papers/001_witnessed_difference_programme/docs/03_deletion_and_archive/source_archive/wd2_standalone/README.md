# WD2 standalone evidence edition

*Finite Distinction Carriers and History Escape*, version 1.1.0, was prepared for
author review on 2026-10-08. The standalone package recorded WD2-T1 in Lean,
along with finite instance checks and prose for the other results. The WDP
ledger binds the later general Lean proofs.

- [Manuscript](../../../01_substantiated/wd2_finite_distinction_carriers.md)
- [TeX source](../../../01_substantiated/wd2_finite_distinction_carriers.tex)
- [WD2 change log](../../../01_substantiated/wd2_change_log.md)
- [Standalone claim ledger](wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md)
- [Later WDP ledger](../../../01_substantiated/wd2_claim_ledger.md),
  [Lean module](../../../../lean4/WitnessedDifference/FiniteDistinction.lean), and
  [Python implementation](../../../../code/witnessed_difference/finite_distinction.py)
- [Standalone Lean source](lean4/FiniteDistinction.lean),
  [axiom census](lean4/Census.lean), [toolchain pin](lean4/lean-toolchain),
  and [Python checker](code/finite_distinction.py)
- [Reading notebook](jupyter_notebooks/001_reviewer_wd2_finite_distinction_carriers_and_history_escape.ipynb)
- [Text and notebook licenses](LICENSE) and [packaging utility license](LICENSE-CODE)

From this directory, run the standalone finite examples with pytest installed.

```sh
python -m pytest -q code/tests/test_proved_rows.py
```

With the pinned Lean toolchain installed, run `lake build` in `lean4/` for
the standalone WD2-T1 source.

## Provenance

The previous location was
`atlas/archive/060_witnessed_difference_finite_distinction_carriers_and_history_escape/`
at Git revision `c9665e6c62639af8194830772e49c2aa2526c7df`. The manuscript,
TeX, and change log at the links above match the previous files byte for byte.

The retired ZIP, SHA-256
`d4084fca632d469319f19dc8a153b24cb4f9870d9fc5131c83dab1771536dc39`,
supplied `LICENSE-CODE`, `code/deposit_paths.py`, `lean4/lean-toolchain`,
both `scripts/` files, and `verify_deposit.py`. The Windows launcher keeps
the CRLF bytes of the checked-out file. The retired WD2 PDF had SHA-256
`bfde9db520ebff50b33561e446e48e3c5c2c8c44deaf0591d4f92c83b381a123`.

[Original README](README.original.md), [original manifest](MANIFEST.sha256),
[original checksums](SHA256SUMS), and [original release guide](docs/quick_start.md)
describe the previous deposit layout and its packaging commands.

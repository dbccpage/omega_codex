# `code/` — Python and Rust verification source for PO-000

Top-level `code/` modules **are** the production Python source of this deposit,
with pytest tests under `code/tests/`. Standalone Rust numerical checks live
under [`code/rust/`](rust/README.md) (`entropy_taylor.rs`,
`graph_state_timing.rs`), and §§6.4–6.6 / 7.8.1–7.8.3 republication scripts,
Brev simulation drivers, PRA Aer driver (`bond_sign_swap.py`), QPU runner
(`qpu_experiment.py`), and evidence checks (`verify_evidence.py`) live under
`code/republication/`. There is no `src/po000/` layout.

*Historical note (2026-08-31, v6.3 Zenodo republication):* an earlier
revision of this file described `code/` as a "flat compatibility mirror" of a
production package at `src/po000/` with tests at a root `tests/`, synced by
`scripts/sync_code_mirror_from_src.py`. That src-layout migration was never
applied to this deposit — no `src/` or top-level `tests/` directory exists
here — so the mirror doctrine was false and is withdrawn. The migration
scripts were first retained under `scripts/` marked historical, then deleted
outright on 2026-08-31 by author decision (along with the dormant
`check_claim_ir.py` gate); this note is their remaining record.

## Dependencies

Standard library + `numpy` + `scipy` + `pytest`. The exact certificate rail runs on
the stdlib-only engine in [`exactsym.py`](exactsym.py) (rationals, exact
matrices, and the small symbolic surface the certificates need); the
numerical replay rail uses numpy and scipy. `matplotlib` is optional and only
needed by the notebooks. The v6.4 exact Taylor-coefficient module
`short_time_jets.py` as well as `polynomial_onset.py`, `local_persistent_zero.py`,
and `derivation_replays.py` additionally require SymPy (`pip install .[jets]`
from the package root). Its targeted cases include exact onset and
locality controls plus numerical remainder checks; they do not certify
the analytic infinite-volume theorem.

## Verify

```bash
# from the package root
python -m pytest code/tests
```

(`pyproject.toml` sets `testpaths = ["code/tests"]` and
`pythonpath = ["code"]`, so a bare `python -m pytest` from the root is
equivalent.)

To replay the claim ledger and verify the receipt independently:

```bash
PYTHONPATH=code python code/replay.py --output build/verification/current_run.json
python code/verify_certificate.py build/verification/current_run.json
python -I -B code/republication/verify_evidence.py
```

See [`rust/README.md`](rust/README.md) to rebuild `code/rust/entropy_taylor.rs` and
`code/rust/graph_state_timing.rs` against Anomalon's `linear_algebra` crate.

Notebooks add the flat directory to their path and use bare imports:

```python
sys.path.insert(0, str(ROOT / "code"))
from falsification_sandbox import run_all_breaks
```

## Lean honesty (public sentence)

Lean certifies the algebraic RE hierarchy, abstract defect transfer, the
Theorem 4.2 weighted/orbit singleton cores, and the §7.4 observer-visibility
layer; the short-time quantum bound is paper-proved with Python finite
replays — not a Lean quantum theorem. Per-file Lean build status is in
`../lean4/README.md`.

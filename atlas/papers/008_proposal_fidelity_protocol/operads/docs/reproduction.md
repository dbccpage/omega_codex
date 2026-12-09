# Reproduction Guide: Canonical Operads Paper

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:** Offline execution inside `omega_codex_1` (and sibling `C:\Users\a343o\source\repos\anomalon` for World C checks) with `PYTHONUTF8=1`, `PYTHONIOENCODING=utf-8`, explicit pytest `--basetemp`, and sequential single-active-build execution for `cargo` and `lake`.
- **`supplies_terms`:** Exact offline verification commands for paper hygiene, reference oracle parity, canonical Lean/Rust/DAG targets (once M2–M6 land), and `anomalon` parity.
- **`Receipt`:** Listing a command here does not claim it was executed; inspect recorded command output and exit status for each run.

---

## 1. Paper & Documentation Hygiene Checks (M1a)

Run from the `omega_codex_1` repository root:

```powershell
py -3.12 -m pytest -q experiments/anomalon/moscow/operads/tests atlas/papers/008_proposal_fidelity_protocol/operads/tests --basetemp=.pytest_tmp_m1a
Remove-Item -Recurse -Force .pytest_tmp_m1a -ErrorAction SilentlyContinue
py -3.12 -m unittest discover -s atlas/papers/008_proposal_fidelity_protocol/pfp/tools -p test_publication_checks.py -v
```

---

## 2. Reference Oracle Replay (`experiments/pfp/operads/` & `experiments/woland_swarm/`)

Run sequentially from `omega_codex_1`:

```powershell
py -3.12 -m unittest discover -s experiments/pfp/operads/code/tests -v
cargo test --offline --manifest-path experiments/pfp/operads/code/rust/Cargo.toml
cargo clippy --offline --manifest-path experiments/pfp/operads/code/rust/Cargo.toml --all-targets -- -D warnings
lean experiments/pfp/operads/lean4/PfpOperads.lean
lean experiments/pfp/operads/lean4/Subcolours.lean
lake -d experiments/woland_swarm/lean4 build
```

---

## 3. Full Consolidation Replay Targets (M2–M7)

Once Milestones M2–M6 have landed, execute sequentially (never running concurrent `cargo` or `lake` builds):

```powershell
# Canonical Lean 4.33.0 consolidation
lake -d fm/lean build OmegaEngineMoscowOperads

# Canonical Rust crate & live World B crates
cargo run --offline --manifest-path code/rust/Cargo.toml -p omega_operad_canon -- check
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_moscow_operads -p omega_operad_canon -p engine_operad_theory -p omega_operads -p pfp_operads -p omega_obstruction_transfer -p engine_symbol_host_runtime
cargo clippy --offline --manifest-path code/rust/Cargo.toml -p omega_moscow_operads --all-targets -- -D warnings

# Canonical Derivation DAG & Python suites
py -3.12 experiments/anomalon/moscow/operads/dag/validate_operad_dag.py
py -3.12 -m pytest -q experiments/anomalon/moscow/operads/dag/tests experiments/pfp/pfp_core/workflow_families/tests/test_families.py --basetemp=.pytest_tmp_replay
```

---

## 4. Source Provenance

Byte lengths and SHA-256 digests for pinned baseline inputs are recorded in [`source_provenance.json`](source_provenance.json).

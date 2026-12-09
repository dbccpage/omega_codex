# DAG Operational Tooling & E2E Tests (`anomalon/omega_engine/operations/operations/dag/`)

- **AuthorityEffect:** None.
- **Namespace package note:** Keep no `__init__.py` in `anomalon/omega_engine/operations/operations/`, `anomalon/omega_engine/operations/operations/dag/`, `anomalon/omega_engine/operations/operations/dag/v2_tools/`, `anomalon/omega_engine/operations/operations/dag/taxonomy/`, or `anomalon/omega_engine/operations/operations/dag/e2e_dag_v2/` so PEP 420 namespace imports (`python3 -m anomalon.omega_engine.operations.operations.dag...`) work without shadowing or `sys.path` overrides.

## Layout

| Subdirectory | Role | Authoritative Data / Target Scope |
|---|---|---|
| [`v2_tools/`](v2_tools/migrate_v1_to_v2.py) | DAG v2 migration (`migrate_v1_to_v2.py`), artifact-locator path repair (`repair_evidence_paths.py`), F2 replay-source generator (`rebuild_f2_replay_sources.py`), and unit/regression tests. | Reads/writes [`dag/derivation_dag.json`](../../../../../dag/derivation_dag.json), [`dag/v2/`](../../../../../dag/v2/README.md), and [`dag/taxonomy/`](../../../../../dag/taxonomy/README.md). |
| [`taxonomy/`](taxonomy/catalogue.py) | Subject taxonomy crosswalk generator/validator (`catalogue.py`), inventory comparison (`compare_inventory.py`), and unit/extension tests. | Reads/writes JSON/TSV registries and crosswalks kept in [`dag/taxonomy/`](../../../../../dag/taxonomy/README.md). |
| [`e2e_dag_v2/`](e2e_dag_v2/pyproject.toml) | Opaque-box 4-tier E2E `pytest` suite (`harness/`, `fixtures/`, `tier1/`–`tier4/`, and `test_harness_selfcheck.py`). | Exercises DAG v2 invariants, terms supply, taxonomy checks, Rust `dag_v2_gate`, SQLite/PostgreSQL stores, reader/paper pipelines. |

Frozen historical evidence/replay scripts inside [`dag/derivations/`](../../../../../dag/derivations/) remain in place beside their SHA-256 receipts, and bounded-context application code remains in [`apps/`](../../../../../apps/).

## Commands

Run from the repository root (`omega_codex/`):

```sh
# Taxonomy crosswalk generation, check, and DAG v2 extension check
python3 -m anomalon.omega_engine.operations.operations.dag.taxonomy.catalogue generate
python3 -m anomalon.omega_engine.operations.operations.dag.taxonomy.catalogue check
python3 -m anomalon.omega_engine.operations.operations.dag.taxonomy.catalogue check --v2-root dag/v2
python3 -m unittest discover -s anomalon/omega_engine/operations/operations/dag/taxonomy -p "test_*.py"

# DAG v2 migration, evidence path repair, and F2 replay source checks
python3 -m anomalon.omega_engine.operations.operations.dag.v2_tools.migrate_v1_to_v2 --v1-path dag/derivation_dag.json --taxonomy-dir dag/taxonomy --out-dir dag/v2
python3 -m anomalon.omega_engine.operations.operations.dag.v2_tools.repair_evidence_paths
python3 -m anomalon.omega_engine.operations.operations.dag.v2_tools.rebuild_f2_replay_sources --check
pytest anomalon/omega_engine/operations/operations/dag/v2_tools/test_repair_evidence_paths.py
python3 -m unittest discover -s anomalon/omega_engine/operations/operations/dag/v2_tools -p "test_migrate*.py"

# Opaque-box 4-tier DAG v2 E2E test suite
pytest -c anomalon/omega_engine/operations/operations/dag/e2e_dag_v2/pyproject.toml
```

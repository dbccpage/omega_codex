# Milestone 13: Rust port of the normal forms package

This record covers DER-10051 through DER-10055. Each node is one module of the crate `code/rust/checks/normal_forms`, which ports the simplex-normal-forms Python package at source commit 17a9adf. The nodes are DERIVED with status `RUST_VERIFIED`. They have no Lean module. Each takes the Lean-core host admission `S0_lean_core_host` from OWE-01, which does not place it on rungs R1 through R7. They sit on band B-GEO next to DER-10050.

## What is checked

Each test replays a case from the Python test suites, or a seeded case run through the Python, and compares the Rust result with an output recorded from the Python at 17a9adf. A pass shows that the port gives the same verdicts, messages and numbers as the pinned Python on the replayed cases. It does not show that any contract statement holds. No obligation of the source contracts (OWE-7000 through OWE-7608) is discharged. The `motivates_bridge` arrows from these nodes point at the obligations whose contracts a module evaluates, so that a later proof knows where the finite replay lives.

The contracts are read from the one-time JSON conversion in `dag/derivations/10_snf_retirement/contracts_json/`: 121 files and `MANIFEST.json`. For each file the manifest records the source path, the source blob, the SHA-256 of the source YAML and the SHA-256 of the JSON copy. All 121 entries were checked on 2026-11-17: each JSON hash matches the file here, and each source hash matches both the blob at 17a9adf and the copy in the root `normal_forms/` tree. The source Python is kept in `atlas/papers/080_simplex_normal_forms_source/code/python/` and is not run.

Run the tests from `code/rust` with `cargo test -p normal_forms`. There are 170 tests in 29 test files.

## Module map

| Node | Module | Python source | Test files | Tests |
| --- | --- | --- | --- | --- |
| DER-10051 | `src/contracts` (and `src/lib.rs`) | `contract_model.py`, `contract_paths.py`, `nf_contract_parser.py`, `validate_v0.py`, `validate_v1.py`, `_golden_nfs/*.py`, `schema_totality.py`, `nf_evaluator.py`, `catalog.py` (load, list, validate) | `contracts_catalog.rs`, `contracts_evaluator.rs`, `contracts_model.rs`, `contracts_mutations.rs`, `contracts_totality.rs` | 34 |
| DER-10052 | `src/cochain` | `rop/*.py`, `sales_cochain.py`, `bqnf_repair.py`, `bqnf_extrema.py`, `domain/bqnf_validator.py`, `domain/bqnf_fsign.py`, `domain/fixture_ports.py`, `bqnf_fixture_loader.py`, `relational_eval.py`, `sn_forms.py`, `sn_dispatch.py`, `evaluator.py` | `cochain_bqnf_fsign.rs`, `cochain_bqnf_validator.rs`, `cochain_fixtures.rs`, `cochain_normal_forms.rs`, `cochain_pyval.rs`, `cochain_quantile_boundaries.rs`, `cochain_rop.rs`, `cochain_sn_forms.rs`, `cochain_store.rs`, `cochain_streams.rs` | 44 |
| DER-10053 | `src/domain` | `tower/grammar.py`, `tower/parser.py`, `tower/golden_corpus.py`, `domain/relational.py`, `domain/relational_advanced.py`, `domain/relational_extensions.py`, `domain/topology.py`, `domain/tower_forms.py`, `domain/quantum_forms.py`, `domain/reconciliation.py`, `domain/asrf.py`, `domain/contract_validation.py`, `domain/contracts.py`, `domain/nf_domain_index.py`, `domain/examples.py` | `domain_contracts.rs`, `domain_forms_reference.rs`, `domain_relational_properties.rs`, `domain_relational_reference.rs`, `domain_research_forum.rs`, `domain_tower_golden.rs` | 25 |
| DER-10054 | `src/composition` | `multi_hop_composition.py`, `reconciliation_example.py`, `observer_freshness_example.py`, `paid_revenue_example.py`, `unverified_certificate_example.py` | `composition_examples.rs`, `composition_multi_hop.rs` | 36 |
| DER-10055 | `src/ir` | `ir_kernel.py`, `ir_subsumption.py`, `ir_wiring.py`, `ir_lowering.py` | `ir_kernel.rs`, `ir_lowering.rs`, `ir_pyrandom.rs`, `ir_subsumption.rs`, `ir_wiring.rs` | 31 |

`tests/ir_support.rs` and `tests/composition_support/mod.rs` hold shared test helpers and have no tests of their own, so they are not listed as checks on any node.

The `derives` arrows follow the crate's imports: DER-10051 to DER-10052 (the SN dispatch reads the contract JSON copies), DER-10052 and DER-10053 to DER-10054 (the composition uses the cochain value helpers and BQNF validator, and the domain reconciliation and ledger checks), and DER-10053 and DER-10054 to DER-10055 (the IR kernel uses the relational types and the sealed loss ledger). DER-10050 to DER-10052 records that the BQNF repair applies coboundary deltas, and DER-10050 refuses a defect with nonzero circulation, which no delta makes exact.

## Bridges to the source obligations

| Node | Obligations |
| --- | --- |
| DER-10051 | OWE-7000 (1NF), OWE-7004 (5NF project-join), OWE-7308 (schema totality), OWE-7326 (BQNF repair) |
| DER-10052 | OWE-7325 (BQNF exactness), OWE-7326 (BQNF repair), OWE-7109 (PDNF), OWE-7115 (RPNF), OWE-7118 (SCNF) |
| DER-10053 | OWE-7003 (4NF), OWE-7006 (BCNF), OWE-7010 (NF2 nest and unnest), OWE-7600 (tower round trip), OWE-7601 (one outer packet) |
| DER-10054 | OWE-7304 (unverified receipt), OWE-7325 (BQNF exactness) |
| DER-10055 | OWE-7604 through OWE-7608 (wiring laws) |

Every obligation stays `OPEN_PROOF_OBLIGATION`.

## Left out

- `ai.py` (the RAG and MCP layer).
- The SQLite glue: `db_context.py`, `normal_forms_schema.sql` execution, and the installation of SQLite triggers. The schema totality port produces the same fence text and evaluates it in memory.
- Catalog migration and inventory tooling, and the scripts under `scripts/`.
- The `bytes` cases of the scalar-semantics test in `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_lowering_scalar_semantics.py`: 11 of its 36 pairs. JSON has no bytes value.
- The `main()` demos of the example modules. Their cases are replayed in the tests.

## Behaviour differences

- **Order.** Maps and sets iterate in sorted order, where the Python used insertion or hash order. Messages that print a set or a dict are normalised to sorted order before they are compared.
- **SQLite.** The SQLite database is replaced by an in-memory store that keeps the observable SQLite behaviour the results depend on: trigger order, the `UNIQUE` and `CHECK` messages, the compensated `SUM` (Kahan-Babuska-Neumaier in rowid order), and rowid order for unordered queries. The SQL text from `ir_lowering` matches the Python byte for byte. The tests that executed triggers in Python check the same verdicts through the Rust kernel.
- **Random draws.** CPython's MT19937 `random.Random` is ported for integer seeds (`src/ir/pyrandom.rs`), so the seeded tests use the same draws as the Python.
- **YAML.** Contracts are read only through the JSON copies. Labels and messages say `.json` where the Python said `.yaml`.
- **Number formats.** Integers are `i64` where the Python had arbitrary-precision integers, so an overflow is a refusal rather than a larger number. `f64` is used only where the Python used `float`.
- **Known source defect.** The domain index `normal_forms/domain/nf_domain_index.yaml` (JSON copy `contracts_json/domain/nf_domain_index.json`) lacks `qm_classical` in the source as well. The port loads the top-level index `contracts_json/index.json` instead.

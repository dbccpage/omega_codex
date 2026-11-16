# Source derivation corpus and BQNF records

Milestone m8 receipts the source derivation index, the twelve corpus slices, and the BQNF fixtures, signatures, obligation map, and receipts. Twenty-two inventory paths are recorded. Those files restate obligations already recorded in m1 through m7, or they are wording notes, counts, deploy notes, fixtures, archived comparisons, or records owned by a later milestone. This milestone adds no node and no ledger row. No Lean module is built on this branch. The id block OWE-7700 through OWE-7749 was empty before this milestone and stays empty. Bands B-INTAKE, B-GEO, and B-PHYS receive no assignment from this milestone. The nodes stay off rungs R1 through R7. No result on this branch states a new corpus obligation, so no ledger row carries the earlier branch sentence. The comparison base is b5b912bc70c2239dc96226c8404f0730475d2ff4.

Python sources were not copied into this repo. This milestone runs no Python.

The index records bqnf.obligation.boundary_exactness and bqnf.obligation.boundary_repair_soundness are owned by m5, as OWE-7325 and OWE-7326. Checked-slice Lean records the source marks as checked are owned by m9. Those names are residual zero, circulation of a coboundary, a nonzero circulation with no potential, declared-face nilpotence, grouped integer sum agreement, and the separation of that nilpotence from the grouped sum. bqnf.rust_exactness_checker is owned by m10. bqnf.simulator_replay and evidence.frozen_python_rust_v1 are archived comparisons that this repo does not rerun and does not import as Python, so those rows are none. src.disagreement.bigquery_wording is a wording note, so that row is none.

DER-102 states pointed initiality, not the witnessed-difference separation, so that row links to DER-01. Vendored cochain records link to DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, and OWE-4548.

Corpus src rows that only record wording, counts, deploy notes, or paths outside this inventory are none with that reason on the corpus file receipt. src.derivation.plan_01_wdp_obnf and src.derivation.plan_02_subsumption cite paths outside this inventory. The three src.physics rows are wording notes. The corpus receipt lists every node id the file indexes.

DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours. None of these receipt rows names them.

| Path | Node |
| --- | --- |
| dag/derivation_dag.json | OWE-7325, OWE-7326, DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, OWE-4548 |
| dag/derivations/bqnf/counterexamples.json | OWE-4547, OWE-3389 |
| dag/derivations/bqnf/fixtures/cochain_cases.json | none |
| dag/derivations/bqnf/fixtures/simulator_cases.json | none |
| dag/derivations/bqnf/lean_signatures.json | DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, OWE-4548 |
| dag/derivations/bqnf/obligation_map.json | OWE-7325, OWE-7326 |
| dag/derivations/bqnf/receipts/frozen_python_rust_v1.json | none |
| dag/derivations/bqnf/receipts/lean_build.json | DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, OWE-4547, OWE-4548 |
| dag/derivations/bqnf/receipts/python_simulator.json | none |
| dag/derivations/bqnf/receipts/rust_checker.json | none |
| dag/derivations/corpus/01-classical/nodes.json | OWE-7000, OWE-7001, OWE-7002, OWE-7003, OWE-7004, OWE-7005, OWE-7006, OWE-7007, OWE-7008, OWE-7009, OWE-7010 |
| dag/derivations/corpus/02-change/nodes.json | OWE-7300, OWE-7301, OWE-7302, OWE-7303, OWE-7304 |
| dag/derivations/corpus/03-observation/nodes.json | OWE-7305, OWE-7050 |
| dag/derivations/corpus/04-evidence/nodes.json | OWE-7306, OWE-7307, OWE-7308 |
| dag/derivations/corpus/05-adjunct/nodes.json | OWE-7322, OWE-7323, OWE-7324 |
| dag/derivations/corpus/05-derivation/nodes.json | OWE-7100, OWE-7101, OWE-7102, OWE-7103, OWE-7104, OWE-7105, OWE-7106, OWE-7107, OWE-7108, OWE-7109, OWE-7110, OWE-7111, OWE-7112, OWE-7113, OWE-7114 |
| dag/derivations/corpus/05-measure/nodes.json | OWE-7115, OWE-7116, OWE-7117, OWE-7118, OWE-7119, OWE-7120, OWE-7121, OWE-7122 |
| dag/derivations/corpus/06-representation/nodes.json | OWE-7309, OWE-7310, OWE-7311, OWE-7312, OWE-7313, OWE-7314, OWE-7315, OWE-7316, OWE-7317 |
| dag/derivations/corpus/07-physics-cdt/nodes.json | none |
| dag/derivations/corpus/08-physics-rest/nodes.json | OWE-7318, OWE-7319, OWE-7320, OWE-7321 |
| dag/derivations/corpus/09-docs/nodes.json | none |
| dag/derivations/corpus/10-web-overnight/nodes.json | none |

The Rust check is code/rust/checks/checks_g03/tests/test_snf_retirement_m8.rs.

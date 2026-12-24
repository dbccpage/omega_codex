# VAR-GRAPH-CENSUS-N7-RUST

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> An exact Rust enumeration (integers and exact fractions, no floating point) of every labelled graph on N points for 2 \<= N \<= 7, with the definitions of VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC. For N \<= 6 its printed output is byte-identical to the output of dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py. For N = 7: 2,097,152 labelled graphs; 1,866,256 connected; 725,760 connected Leibnizian graphs, and in each of them the automorphism group is trivial, so Leibnizian and asymmetric coincide on every connected seven-point graph; these are 144 unlabelled graphs; the largest variety is V' = 7, the bound V' \<= N; the V' values over the 144 unlabelled graphs are 19/6 once, 11/3 twice, 4 four times, 9/2 seven times, 5 twenty-nine times, 11/2 fourteen times, 6 sixty-two times and 7 twenty-five times.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 7
- cited Lean, Rust or Python symbols found in their in-repo files: 6
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 4
- counted in-repo Rust or Python files that are not tests: 3
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Exact enumeration for N \<= 7 only; nothing about N = 8 or the large-N regime. The equivalence for every N is VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN; the counts themselves are not proved in Lean. At N = 7 the maximum V' = 7 is the trivial bound N and is attained by 25 unlabelled graphs, so at N = 7 maximal variety does not pick out one graph; at N = 6 the maximum V' = 6 is attained by one unlabelled graph (VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC). Whether a unique maximizer recurs for larger N is not decided. The overclaim scanner checks this node against its Rust run record, dag/derivations/evidence/least_action/verification.json.

## Source status

code/rust/variety_graph (crate tfqm_variety_graph): cargo test passes (27 tests, one of which asserts the N = 6 distribution {4: 1, 5: 6, 6: 1} with one graph at the maximum; the N = 7 census is an ignored release test that compares the counts, the V' multiset and the rendered report with dag/derivations/evidence/least_action/variety_graph_engine/n7_output.txt). An adversarial review reran the N = 7 test, compared the N \<= 6 output with the Python script byte for byte, and killed 17 of 19 mutants (the two survivors change no result). The count 144 agrees with the published count of asymmetric connected graphs on seven points (OEIS A124059, Supplied). The replay harness (code/rust/sciences/physics/verification/least_action_replay/lib.rs) reran the default and ignored tests of this crate on 2026-11-11, all passing, and recorded the run, the toolchain, and the hashes of the crate sources, the expected outputs and the build inputs (the workspace Cargo.toml and Cargo.lock and the sources of the local governance crate) in dag/derivations/evidence/least_action/verification.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/sciences/physics/verification/least_action_replay/lib.rs`

- file: [code/rust/sciences/physics/verification/least_action_replay/lib.rs](../../../../../../../../code/rust/sciences/physics/verification/least_action_replay/lib.rs)
- sha256 (`bytes`): `6ebddbd42120318140cd4b0cc6fb086b8002af99477a9b7a0d469e6b81956155`
- cited in: node.source
- note: no test is cited for this symbol; its crate is least_action_replay
- counts toward the grade: yes

### Rust: `code/rust/variety_fisher/lib.rs`

- file: [code/rust/variety_fisher/lib.rs](../../../../../../../../code/rust/variety_fisher/lib.rs)
- sha256 (`bytes`): `4ab4c1754d072cb736cdcc87a18046e67dd22887a56527dcfa1cabef43a4c9d7`
- cited in: node.rust, node.source, record TFQ-2655

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `census` (rust_symbol) | yes | yes | yes | - | - |
| `leibniz_report_matches_the_python_output` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_graph leibniz_report_matches_the_python_output` |
| `leibnizian_iff_trivial_automorphisms_up_to_five` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_graph leibnizian_iff_trivial_automorphisms_up_to_five` |
| `render_census_report` (rust_symbol) | yes | yes | yes | - | - |
| `seven_points_pinned` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_graph seven_points_pinned` |
| `six_points_matches_the_record` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_graph six_points_matches_the_record` |

- counts toward the grade: yes

### Python: `dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py`

- file: [dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py](../../../../../../dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py)
- sha256 (`bytes`): `99a29b0e40cbe36f14cea9a8c69d9bfb42e19debcbd0054dc07016bf131d38c9`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2655_var_graph_census_n7_rust.md`

- file: [dag/derivations/20_continuum_interface/tfq_2655_var_graph_census_n7_rust.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2655_var_graph_census_n7_rust.md)
- sha256 (`lf-normalised`): `22cd12fbfa61df447a81f0562e891d7b1ef37b9445f2661055e6830a5f2c085b`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2655
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/least_action/variety_graph_engine/mutation_receipt.json`

- file: [dag/derivations/evidence/least_action/variety_graph_engine/mutation_receipt.json](../../../../../../evidence/least_action/variety_graph_engine/mutation_receipt.json)
- sha256 (`lf-normalised`): `b16b1cd580790eb97c499dc504c8ab207f248cca005658b1139d5103541d1f4b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/variety_graph_engine/n6_output.txt`

- file: [dag/derivations/evidence/least_action/variety_graph_engine/n6_output.txt](../../../../../../evidence/least_action/variety_graph_engine/n6_output.txt)
- sha256 (`lf-normalised`): `a93cec94a1dbef4a4ac79994b7cb2558827b0c14267e6253c551624ddee2a95b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/variety_graph_engine/n7_output.txt`

- file: [dag/derivations/evidence/least_action/variety_graph_engine/n7_output.txt](../../../../../../evidence/least_action/variety_graph_engine/n7_output.txt)
- sha256 (`lf-normalised`): `db228ce7947ff123661ee09cd58eb97a9c9328dfc29a0c474d74b578d2c9a20f`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/verification.json`

- file: [dag/derivations/evidence/least_action/verification.json](../../../../../../dag/derivations/evidence/least_action/verification.json)
- sha256 (`lf-normalised`): `9bdf0e8d4721fc3baec15280a0946ad919a802fec254601cc35edbb5a0e04c93`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:hep-th/9203041`

## Routes

Incoming (1):

- `VAR-R-GRAPH-CENSUS-N7-RUST` `COMPUTED`: [VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC](VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):


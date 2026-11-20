# VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For the graph model of Barbour and Smolin (Sec. 4): the m-th neighbourhood of a point i of a connected graph on N points is the graph induced on the points within m steps of i, with i marked; K_ij is the least m at which the marked neighbourhoods of i and j are not isomorphic; R_i = max over j != i of K_ij; V' = sum_i 1/R_i. Everything here is finite: the graphs on N points form a set of 2^(N(N-1)/2) elements, each K_ij is an integer at most N - 1 or undefined, and V' is an exact fraction. A connected graph is Leibnizian (every K_ij defined) if and only if its automorphism group is trivial. Proof: an automorphism sending i to j restricts to a marked isomorphism of the m-th neighbourhoods for every m, so K_ij is undefined; if no automorphism sends i to j, the (N - 1)-th neighbourhoods are the whole graph marked at i and at j and are not isomorphic, so K_ij \<= N - 1. Exhaustive check for N \<= 6: no connected Leibnizian graph for 2 \<= N \<= 5; for N = 6, 5760 labelled graphs, which is 8 unlabelled graphs; over these 8 graphs V' takes the value 4 once, 5 six times and 6 once, so the largest variety V' = 6, the bound V' \<= N, is attained by exactly one graph up to isomorphism (720 labelled copies): at N = 6 maximal variety selects a unique graph.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 1
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

This Python check covers N \<= 6 only; N = 7 (2^21 labelled graphs) is enumerated in Rust by VAR-GRAPH-CENSUS-N7-RUST, and the equivalence for every N is in Lean in VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN, with an unbounded radius (that K_ij \<= N - 1 suffices is not proved in Lean, B-FIN). The count 8 agrees with the published count of asymmetric connected graphs on six points (OEIS A124059, Supplied). Uniqueness of the maximizer is shown for N = 6 only; whether maximal variety selects a unique graph for larger N is not decided here. Corrected 2026-11-11 after review: an earlier version of this record stated that the maximum was not unique, from a check that found the largest value without counting the graphs that attain it. Barbour and Smolin count K from their own indexing; a shift of one changes the numbers, not the equivalence. The N = 6 distribution {4: 1, 5: 6, 6: 1} over 8 unlabelled graphs, with one graph at the maximum, is also asserted by a Rust test (six_points_variety_distribution_has_a_unique_maximizer, crate tfqm_variety_graph), recorded with its crate in dag/derivations/evidence/least_action/verification.json.

## Source status

Exact enumeration of every labelled graph on N \<= 6 points (integers and fractions, no floating point); the number of unlabelled graphs at each value of V' for N = 6 is asserted by the check (labelled count divided by 6!, exact because the automorphism group is trivial); the proof in the statement is prose (Derived), checked against the enumeration for N \<= 6.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/variety_graph/lib.rs`

- file: [code/rust/src/variety_graph/lib.rs](../../../../../../code/rust/src/variety_graph/lib.rs)
- sha256 (`bytes`): `4ab4c1754d072cb736cdcc87a18046e67dd22887a56527dcfa1cabef43a4c9d7`
- cited in: node.rust, record TFQ-2640
- check: `cd code/rust && cargo test -p tfqm_variety_graph six_points_variety_distribution_has_a_unique_maximizer`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `six_points_variety_distribution_has_a_unique_maximizer` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_graph six_points_variety_distribution_has_a_unique_maximizer` |

- counts toward the grade: yes

### Python: `dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py`

- file: [dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py](../../../../../../dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py)
- sha256 (`bytes`): `99a29b0e40cbe36f14cea9a8c69d9bfb42e19debcbd0054dc07016bf131d38c9`
- cited in: node.source, record TFQ-2640
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2639_variety_barbour_smolin_1992.md`

- file: [dag/derivations/20_continuum_interface/tfq_2639_variety_barbour_smolin_1992.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2639_variety_barbour_smolin_1992.md)
- sha256 (`lf-normalised`): `766a9dacd3ed0f3fdd40a50cfc15d960b374fabde544bf615de07f32d5436c9b`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2640_var_graph_leibniz_iff_asymmetric.md`

- file: [dag/derivations/20_continuum_interface/tfq_2640_var_graph_leibniz_iff_asymmetric.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2640_var_graph_leibniz_iff_asymmetric.md)
- sha256 (`lf-normalised`): `c4eb54e4307cbcd3682190a854fc419827ff8e88674afce0bb8d0f66d31c7dcb`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2640
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:hep-th/9203041`

## Routes

Incoming (1):

- `VAR-R-GRAPH-LEIBNIZ-IFF-ASYMMETRIC` `COMPUTED`: [VAR-BARBOUR-SMOLIN-1992-SOURCE](VAR-BARBOUR-SMOLIN-1992-SOURCE.md) (SOURCE_RECORD)

Outgoing (3):

- `VAR-R-GRAPH-CENSUS-N7-RUST` `COMPUTED`: [VAR-GRAPH-CENSUS-N7-RUST](VAR-GRAPH-CENSUS-N7-RUST.md) (COMPUTATIONALLY_CHECKED)
- `VAR-R-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN` `DERIVED_LEAN`: [VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN](VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN.md) (PROVED_LEAN)
- `VAR-R-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN` `DERIVED_LEAN`: [VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN](VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN.md) (PROVED_LEAN)

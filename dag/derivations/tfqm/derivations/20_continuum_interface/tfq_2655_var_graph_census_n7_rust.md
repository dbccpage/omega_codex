# [TFQ-2655] In Rust: the exact census of the Barbour-Smolin graph model up to seven points

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `COMPUTATIONALLY_CHECKED`
> **DAG node**: `VAR-GRAPH-CENSUS-N7-RUST`
> **Parent record**: `TFQ-2640`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

An exact Rust enumeration (integers and exact fractions, no floating point) of every labelled graph on N points for 2 <= N <= 7, with the definitions of VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC. For N <= 6 its printed output is byte-identical to the output of dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py. For N = 7: 2,097,152 labelled graphs; 1,866,256 connected; 725,760 connected Leibnizian graphs, and in each of them the automorphism group is trivial, so Leibnizian and asymmetric coincide on every connected seven-point graph; these are 144 unlabelled graphs; the largest variety is V' = 7, the bound V' <= N; the V' values over the 144 unlabelled graphs are 19/6 once, 11/3 twice, 4 four times, 9/2 seven times, 5 twenty-nine times, 11/2 fourteen times, 6 sixty-two times and 7 twenty-five times.

## Evidence

code/rust/variety_graph (crate tfqm_variety_graph): cargo test passes (27 tests, one of which asserts the N = 6 distribution {4: 1, 5: 6, 6: 1} with one graph at the maximum; the N = 7 census is an ignored release test that compares the counts, the V' multiset and the rendered report with dag/derivations/evidence/least_action/variety_graph_engine/n7_output.txt). An adversarial review reran the N = 7 test, compared the N <= 6 output with the Python script byte for byte, and killed 17 of 19 mutants (the two survivors change no result). The count 144 agrees with the published count of asymmetric connected graphs on seven points (OEIS A124059, Supplied). The replay harness (code/rust/sciences/physics/verification/least_action_replay/lib.rs) reran the default and ignored tests of this crate on 2026-11-11, all passing, and recorded the run, the toolchain, and the hashes of the crate sources, the expected outputs and the build inputs (the workspace Cargo.toml and Cargo.lock and the sources of the local governance crate) in dag/derivations/evidence/least_action/verification.json.

Lean:

- none

Rust:

- `code/rust/variety_fisher/lib.rs::census`
- `code/rust/variety_fisher/lib.rs::render_census_report`
- `code/rust/variety_fisher/lib.rs::leibnizian_iff_trivial_automorphisms_up_to_five`
- `code/rust/variety_fisher/lib.rs::six_points_matches_the_record`
- `code/rust/variety_fisher/lib.rs::leibniz_report_matches_the_python_output`
- `code/rust/variety_fisher/lib.rs::seven_points_pinned`

Files:

- Rust crate `code/rust/variety_graph` (`census`, `render_census_report`)
- expected outputs `dag/derivations/evidence/least_action/variety_graph_engine/n6_output.txt` and `dag/derivations/evidence/least_action/variety_graph_engine/n7_output.txt`
- mutation receipt `dag/derivations/evidence/least_action/variety_graph_engine/mutation_receipt.json`

## Limits

Exact enumeration for N <= 7 only; nothing about N = 8 or the large-N regime. The equivalence for every N is VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN; the counts themselves are not proved in Lean. At N = 7 the maximum V' = 7 is the trivial bound N and is attained by 25 unlabelled graphs, so at N = 7 maximal variety does not pick out one graph; at N = 6 the maximum V' = 6 is attained by one unlabelled graph (VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC). Whether a unique maximizer recurs for larger N is not decided. The overclaim scanner checks this node against its Rust run record, dag/derivations/evidence/least_action/verification.json.

The parent record, with the source and what each continuum step costs, is [tfq_2640_var_graph_leibniz_iff_asymmetric.md](tfq_2640_var_graph_leibniz_iff_asymmetric.md).

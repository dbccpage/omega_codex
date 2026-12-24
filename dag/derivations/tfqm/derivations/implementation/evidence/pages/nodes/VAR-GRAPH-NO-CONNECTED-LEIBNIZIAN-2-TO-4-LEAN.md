# VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> With the definitions of VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN: no connected graph on 2, 3 or 4 points is Leibnizian (no_connected_leibnizian_2, _3, _4). The proof runs a Boolean search checkAll N over every Boolean adjacency table on N points, keeping the symmetric, irreflexive ones that pass a cut test (every nonempty proper point set has an edge leaving it), and looks for an automorphism table that moves a point; checkAll_sound states that checkAll N = true gives every connected graph on N points a nontrivial automorphism, and checkAll 2, 3, 4 = true are evaluated by the kernel (decide +kernel, no native_decide). Witnesses that the definitions are not vacuous: K_01 = 1 on the path on three points (path3_K01); the six-point graph with edges 02 03 05 12 14 23 (mask 694 of the check script) is connected and Leibnizian from the definitions, with K_02 = 2, K_13 = 1 and R_0 = 2 (gk2_connected, gk2_leibnizian, gk2_K02, gk2_K13, gk2_R0).

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 10
- distinct cited Lean declarations covered by a current replay receipt: 10
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

B-N5 (open, finite): N = 5 is not decided in Lean. B-N6-COUNT and B-N6-MAXV (open, finite): the N = 6 count (8 unlabelled, 5760 labelled) and the largest V' = 6 are not proved in Lean; they rest on the exact enumerations (Python for N \<= 6, Rust for N \<= 7 in VAR-GRAPH-CENSUS-N7-RUST). Ledger: dag/derivations/evidence/least_action/variety_graph_lean/admissions.json.

## Source status

fm/lean/Math/Combinatorics/VarietyGraph.lean compiled with Lean 4.35.0 (Lean core only); no_connected_leibnizian_2, _3, _4, checkAll_sound, gk2_leibnizian and gk2_R0 report only propext, Classical.choice and Quot.sound; the decided cases use decide +kernel. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Combinatorics/VarietyGraph.lean`

- file: [fm/lean/Math/Combinatorics/VarietyGraph.lean](../../../../../../../../fm/lean/Math/Combinatorics/VarietyGraph.lean)
- sha256 (`bytes`): `a491bd9efe92bd22812d2a2a3e3e1d862818637c5dcc43753cdb058de4c720bc`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/least_action_lean_replay.json (VarietyGraph), record TFQ-2654
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `VarietyGraph`): recorded sha256 `a491bd9efe92bd22812d2a2a3e3e1d862818637c5dcc43753cdb058de4c720bc` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `VarietyGraph`): recorded sha256 `a491bd9efe92bd22812d2a2a3e3e1d862818637c5dcc43753cdb058de4c720bc` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build VarietyGraph`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `VarietyGraph.checkAll_sound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyGraph.checkAll_sound` |
| `VarietyGraph.gk2_K02` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyGraph.gk2_K02` |
| `VarietyGraph.gk2_K13` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyGraph.gk2_K13` |
| `VarietyGraph.gk2_R0` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyGraph.gk2_R0` |
| `VarietyGraph.gk2_connected` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyGraph.gk2_connected` |
| `VarietyGraph.gk2_leibnizian` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyGraph.gk2_leibnizian` |
| `VarietyGraph.no_connected_leibnizian_2` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyGraph.no_connected_leibnizian_2` |
| `VarietyGraph.no_connected_leibnizian_3` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyGraph.no_connected_leibnizian_3` |
| `VarietyGraph.no_connected_leibnizian_4` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyGraph.no_connected_leibnizian_4` |
| `VarietyGraph.path3_K01` | yes | yes | yes | propext | `#print axioms VarietyGraph.path3_K01` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2654_var_graph_no_connected_leibnizian_2_to_4_lean.md`

- file: [dag/derivations/20_continuum_interface/tfq_2654_var_graph_no_connected_leibnizian_2_to_4_lean.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2654_var_graph_no_connected_leibnizian_2_to_4_lean.md)
- sha256 (`lf-normalised`): `7c230f66b3660a3bef71ee8729c2df96fe5e50a035f64d195fdf2d6690373b4b`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2654
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/lean_receipts/least_action_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json)
- sha256 (`lf-normalised`): `b6756a2ddbb905122d7b48aac6c6795689055af955801f89c1e3b0e87993413a`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/variety_graph_lean/admissions.json`

- file: [dag/derivations/evidence/least_action/variety_graph_lean/admissions.json](../../../../../../dag/derivations/evidence/least_action/variety_graph_lean/admissions.json)
- sha256 (`lf-normalised`): `1d9a6e25d14722c4b519202900c596c45a1e6017b7bc6c964b80c1f7090d609f`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:hep-th/9203041`

## Routes

Incoming (1):

- `VAR-R-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN` `DERIVED_LEAN`: [VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC](VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):


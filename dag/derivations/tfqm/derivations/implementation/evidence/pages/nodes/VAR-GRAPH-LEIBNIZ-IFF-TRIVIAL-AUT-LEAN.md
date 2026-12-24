# VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> In Lean core, a graph on N points is a symmetric irreflexive Boolean adjacency on Fin N. Within g m i v says v is reached from i in at most m steps; Indiff g m i j says the radius-m neighbourhoods of i and j, marked at i and j, are isomorphic (a map f with f i = j, an inverse h on those point sets, adjacency preserved both ways); Leibnizian g says every two distinct points fail Indiff at some radius; IsAut g s t says s is a bijection with inverse t preserving adjacency both ways. For every N and every connected graph g: Leibnizian g holds if and only if every automorphism s fixes every point (leibnizian_iff_trivial_automorphisms). On the way: Indiff g 0 i j always holds, so every K_ij and every R_i is at least 1 (indiff_zero, k_ge_one, r_ge_one); an automorphism sending i to j gives Indiff at every radius (automorphism_indiff); on a connected graph, Indiff at every radius gives an automorphism sending i to j (aut_of_indiff_all). This is the equivalence of VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC, kernel-checked for every N where the enumeration covered N \<= 6.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 6
- distinct cited Lean declarations covered by a current replay receipt: 6
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

B-FIN (open, finite): that indiscernibility at every radius is the same as at radius N - 1 (K_ij \<= N - 1 or undefined) is not proved; the Lean equivalence uses an unbounded radius. VARIETY-SUM (open, finite): V' = sum_i 1/R_i \<= N as a rational sum is not stated; only R_i \>= 1. The definitions follow the check script (dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py); the neighbourhood is the adjacency of g restricted to the Within set, not a separately built graph. Ledger: dag/derivations/evidence/least_action/variety_graph_lean/admissions.json.

## Source status

fm/lean/Math/Combinatorics/VarietyGraph.lean compiled with Lean 4.35.0 (Lean core only); leibnizian_iff_trivial_automorphisms, aut_of_indiff_all, automorphism_indiff, indiff_zero, k_ge_one and r_ge_one report only propext, Classical.choice and Quot.sound. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Combinatorics/VarietyGraph.lean`

- file: [fm/lean/Math/Combinatorics/VarietyGraph.lean](../../../../../../../../fm/lean/Math/Combinatorics/VarietyGraph.lean)
- sha256 (`bytes`): `a491bd9efe92bd22812d2a2a3e3e1d862818637c5dcc43753cdb058de4c720bc`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/least_action_lean_replay.json (VarietyGraph), record TFQ-2653
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `VarietyGraph`): recorded sha256 `a491bd9efe92bd22812d2a2a3e3e1d862818637c5dcc43753cdb058de4c720bc` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `VarietyGraph`): recorded sha256 `a491bd9efe92bd22812d2a2a3e3e1d862818637c5dcc43753cdb058de4c720bc` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build VarietyGraph`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `VarietyGraph.aut_of_indiff_all` | yes | yes | yes | Quot.sound, propext | `#print axioms VarietyGraph.aut_of_indiff_all` |
| `VarietyGraph.automorphism_indiff` | yes | yes | yes | none | `#print axioms VarietyGraph.automorphism_indiff` |
| `VarietyGraph.indiff_zero` | yes | yes | yes | none | `#print axioms VarietyGraph.indiff_zero` |
| `VarietyGraph.k_ge_one` | yes | yes | yes | none | `#print axioms VarietyGraph.k_ge_one` |
| `VarietyGraph.leibnizian_iff_trivial_automorphisms` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyGraph.leibnizian_iff_trivial_automorphisms` |
| `VarietyGraph.r_ge_one` | yes | yes | yes | none | `#print axioms VarietyGraph.r_ge_one` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2653_var_graph_leibniz_iff_trivial_aut_lean.md`

- file: [dag/derivations/20_continuum_interface/tfq_2653_var_graph_leibniz_iff_trivial_aut_lean.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2653_var_graph_leibniz_iff_trivial_aut_lean.md)
- sha256 (`lf-normalised`): `ca327da11db6c0309eb2eac279ad14d3f2d65e8addca851f83468d55cd9563e2`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2653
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

### Documents and data: `dag/derivations/evidence/least_action/variety_graph_lean/claims.md`

- file: [dag/derivations/evidence/least_action/variety_graph_lean/claims.md](../../../../../../dag/derivations/evidence/least_action/variety_graph_lean/claims.md)
- sha256 (`lf-normalised`): `810ce21c4853f413e0052e3ab38e85ef18e686dacd48d4ecb7db37a3945dc7f5`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:hep-th/9203041`

## Routes

Incoming (1):

- `VAR-R-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN` `DERIVED_LEAN`: [VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC](VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):


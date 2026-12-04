# MAJ-IMPORT-KITAEV-CHAIN

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `IMPORTED_ASSUMPTION`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The spinless p-wave Kitaev chain H = -sum(t c_j^dag c_{j+1} + Delta c_j c_{j+1} + h.c.) - mu sum(c_j^dag c_j - 1/2), its BdG spectrum, the phase region |mu| \< 2t with Delta nonzero, and the sweet-spot form H = -i t sum gamma_{2j} gamma_{2j+1} with free edge modes gamma_1, gamma_{2L} are imported models.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 7
- distinct cited Lean declarations covered by a current replay receipt: 7
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- Kitaev 2001 chain Hamiltonian and topological phase table

## Bottleneck

The fermion Hamiltonian, the BdG spectrum, the phase region as a physical claim, and a wire without disorder or trivial subgap states stay imported. The index split and the two integer comparisons are one finite reading of the sweet-spot labels and the stated bound. They do not select a topological phase.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-C6 claims DEFINITION; audited status IMPORTED_ASSUMPTION

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

- file: [atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean](../../../../../../atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean)
- sha256 (`bytes`): `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071`
- cited in: node.lean, record TFQ-1167
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json) (module `papers.core.majorana.lean4.MajoranaCore`): recorded sha256 `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `KitaevSweetSpotChain` | yes | yes | yes | module-level | `#print axioms KitaevSweetSpotChain` |
| `disjoint_majorana_pair_commute` | yes | yes | yes | module-level | `#print axioms disjoint_majorana_pair_commute` |
| `mzm_boundary_decoupling` | yes | yes | yes | module-level | `#print axioms mzm_boundary_decoupling` |

- counts toward the grade: yes

### Lean: `fm/lean/ProofChecks/KitaevChainImport.lean`

- file: [fm/lean/ProofChecks/KitaevChainImport.lean](../../../../../../lean4/KitaevChainImport.lean)
- sha256 (`bytes`): `1a3b19e68a5eabbcc2e289a60aaa9f0ca22d0bf5ce93d4800d69a5813998b36f`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_maj-import-kitaev-chain_lean_replay.json (KitaevChainImport), record TFQ-1167
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_maj-import-kitaev-chain_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_maj-import-kitaev-chain_lean_replay.json) (module `KitaevChainImport`): recorded sha256 `1a3b19e68a5eabbcc2e289a60aaa9f0ca22d0bf5ce93d4800d69a5813998b36f` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build KitaevChainImport`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `KitaevChainImport.edgeAbsent` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms KitaevChainImport.edgeAbsent` |
| `KitaevChainImport.edgeWitness` | yes | yes | yes | none | `#print axioms KitaevChainImport.edgeWitness` |
| `KitaevChainImport.insidePoint` | yes | yes | yes | none | `#print axioms KitaevChainImport.insidePoint` |
| `KitaevChainImport.outsidePoint` | yes | yes | yes | none | `#print axioms KitaevChainImport.outsidePoint` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem.md)
- sha256 (`lf-normalised`): `2f55c0f24f87388cfa9d7a4a7d832f34c0fa30b857d344811f4336f634c1684b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md)
- sha256 (`lf-normalised`): `c6a3554eb30108d6294ec0ab42952efacd3f5deff58b23b0bf69d061978ac914`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/28_majorana/tfq_1167_maj_import_kitaev_chain.md`

- file: [dag/derivations/28_majorana/tfq_1167_maj_import_kitaev_chain.md](../../../../../../dag/derivations/28_majorana/tfq_1167_maj_import_kitaev_chain.md)
- sha256 (`lf-normalised`): `023bfda0c990d9a99d7d722e85cf7909ea830fd8548bcedacdb08c6fcf4de7cd`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1167
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-IMPORT-KITAEV-CHAIN` `CONDITIONAL_ON_IMPORT`: [DS-QM212-MAJORANA-PROBLEM](DS-QM212-MAJORANA-PROBLEM.md) (PROVED_LEAN), [MAJ-HARDWARE-NARRATIVE-QUARANTINE](MAJ-HARDWARE-NARRATIVE-QUARANTINE.md) (DEFINITION)

Outgoing (2):

- `APP-R-MAJ-KITAEV-EDGE-INDEX-DISJOINT` `DERIVED_LEAN`: [MAJ-KITAEV-EDGE-INDEX-DISJOINT](MAJ-KITAEV-EDGE-INDEX-DISJOINT.md) (PROVED_LEAN)
- `APP-R-MAJ-KITAEV-SWEETSPOT-EXACT` `COMPUTED`: [MAJ-KITAEV-SWEETSPOT-EXACT](MAJ-KITAEV-SWEETSPOT-EXACT.md) (COMPUTATIONALLY_CHECKED)

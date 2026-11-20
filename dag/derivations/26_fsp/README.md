# Stage 26 · The fermion sign

The 41 TFQM records in this directory accompany the finite-graph fermion-sign paper. Each document keeps its TFQ identifier and source status. The graph extract carries its UUID, governing obligation and parent, the corresponding FSP node, and every TFQM route with a stage node as an input or output. These are source records from TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`. [Stage graph extract](../integration/tfqm/stage_26_fermion_sign.json) · [Paper and claim ledger](../../../atlas/archive/fermion_sign_on_finite_graphs/README.md)

## Reading the claims

| Record | Scope |
|---|---|
| [TFQ-0406 · Switching normal form](tfq_0406_fsp_switching_normal_form.md) | On a fixed labelled graph with a supplied rooted spanning forest, the chord coordinates classify the vertex-switching classes. |
| [TFQ-0408 · Protected Hubbard representations](tfq_0408_fsp_hubbard_protected_representations.md) | Positivity depends on the representation and its determinant pairing. The record retains negative fields outside those terms. |
| [TFQ-1219 · Hinge lineons](tfq_1219_fsp_hinge_lineon_sign_claim.md) | Finite ordering and collision checks support the computational-control record. A physical sign-free claim still requires a fermionic model, path expansion and nonnegative weights. |
| [TFQ-1220 · Master dichotomy](tfq_1220_fsp_master_dichotomy_refuted.md) | The proposed involution-or-NP-hard dichotomy is refuted. Exact cancellation can occur without an equal-weight pairing. Efficient sampling for a specified family remains open. |

The source graph records five Lean-proved nodes, five prose-proved nodes, four computationally checked nodes, one definition, one conditional result, fourteen imported assumptions, ten open nodes and one refutation. TFQM uses separate status fields for documents and nodes. In particular, four `COMPUTATIONAL_CONTROL` records have `COMPUTATIONALLY_CHECKED` nodes, and ten `OPEN_OBLIGATION` records have `OPEN` nodes.

## Routes and evidence

Each route keeps its complete input list and its output. Of 44 incident routes, 41 produce a stage node. Two lead into finite QCD and one into Majorana pairing. Across these routes, 13 node identifiers belong to other stages. The extract lists those external identifiers and preserves TFQM’s route semantics. Omega’s consolidated DAG at `40ec94a1a98c243099e6af169146606d3b445be1` has no node with any of these 41 FSP identifiers or their corresponding TFQ identifiers. [Pinned TFQM graph](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivation_dag.json)

The written companion includes both fermion-sign and Majorana arguments. Its three stale manuscript links now point to the TFQM archive. Evidence outside the migrated files is linked at the source revision, including the stage’s 17 Python checkers and 13 companion records. This transfer checked record contents, reference targets and graph membership. The checks described in the historical documents retain their original dates and scope. [Written proofs](sources/fermion_sign_and_majorana_proofs.md) · [TFQM checker directory](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivations/26_fsp/checks)

# Omitted edge

AuthorityEffect: None.

Language: binary marks, pairwise agree or differ, and XOR. Task: decide whether the swarm may act. Cost: one omitted bit, the CA requirement. Those three are fixed before the next sentence. Inside that class, XOR of the three differ-bits decides one triangle. This is not a minimum over a larger language. New operation kinds: 0. New glyphs: 0. The [S(n)](../../../../../education/002_sn/README.md) and [MSS-N](../../../../../education/003_mssn/README.md) grammars are not edited.

Two agents' requirements are kept. A and B must agree. B and C must agree. The manager's summary does not say what C and A must do. The participants' marks and corrections stay on their accounts.

When CA is agree, the assignment 000 satisfies all three. When CA is differ, each pair has an assignment and the three together have none. Both triples have the same summary. The summary does not decide the task. Restoring CA separates them. Changing a requirement is a further decision by the parties, recorded apart from the summary.

One XOR on a second disjoint cycle is not fixed by the first cycle's XOR. The follow-up records that a second application of the same operation would be required for that wider task. No new operation is added. Ceiling: two XOR applications, one per cycle. Upgrade when a cost measure charges operation kinds rather than applications.

[DER-155](../../../../atlas/documentation/atlas_claim_ledger.md#der-155) records `cycle_parity_iff`: an assignment with `s i xor s ((i+1) mod n) = l i` exists iff the xor-fold of `l` is false. Its derivation line is "No path mapped in the DAG or by node ID under the derivation directory." This note does not derive DER-155. [DER-52](../../../../atlas/documentation/atlas_claim_ledger.md#der-52) is the three-window fixture in which each pair works and the triple does not. The summary that drops CA is not that fixture. The bridge is proposed.

## ATLAS-008-TRIANGLE: the summary that drops CA

Owner: `lean4/OmittedEdgeTriangle.lean`.

- **Statement** For binary marks and agree-or-differ on AB, BC, and CA, the three requirements have a common assignment exactly when the three differ-bits XOR to false. The all-agree triple is satisfied by 000. The triple that agrees on AB and BC and differs on CA has each pair satisfiable and no common assignment. The summaries that keep only AB and BC are equal, and the two CA requirements are not.
- **Holds On (Terms)** `S0_lean_core_host` for the Lean file. Marks are `Bool`. The operation is XOR. No root-path hypothesis is used. OWE-05 is not a term of this statement.
- **Discharges / Extends** Discharges no DAG node. Does not derive DER-155 or DER-52. The bridges to those nodes, and to DER-367 through DER-372 and DER-14852, stay proposed.
- **Counterexamples / Excluded Scope** countermodel: Agree-agree-agree and agree-agree-differ share a summary, and only the first has an assignment. obstructs: From the summary that drops CA, the parties can decide whether the swarm may act.
- **Lean / Rust / Receipt Pointers** [OmittedEdgeTriangle.lean](../../../../../lean4/OmittedEdgeTriangle.lean). Rust replay of all eight requirement triples: [omitted_edge.rs](../../../../code/rust/three_role_gate/omitted_edge.rs). Not entered in `dag/derivation_dag.json`.

The eight triples are the agree-or-differ assignments of AB, BC, and CA. Four have even differ-bit parity and a witness. Four do not.

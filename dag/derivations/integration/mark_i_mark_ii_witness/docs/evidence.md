# Evidence and derivations

The four records for each claim, statement, evidence, run, and authority, are the columns of `claims.md`. This note is the cross-link.

## What was checked

P1–P13 are the Lean declarations in `../../../../../lean4/DerivationSources/integration/mark_i_mark_ii_witness/lean4/MarkWitnessFinite.lean` and `../../../../../lean4/DerivationSources/integration/mark_i_mark_ii_witness/lean4/ConditionalBookkeeping.lean`. The Rust file `../code/tests/finite_claims.rs` checks the same finite carriers. The commands and the axiom list are in `run.md`.

Original bytes and hashes are in `../original/README.md`. The historical snapshot hash of the Mark note matches the file now at `../original/mark_semantics_note.md`. The two later Fugu files match the hashes named in `dag/derivations/09_information/incidence_identity.md`.

## DAG nodes already in the graph

These links are documentation context. They are not derivation edges, and this paper adds none.

| Node | Bucket and status detail | What it contributes here | What it does not contribute |
| --- | --- | --- | --- |
| DER-01 | DERIVED, `LEAN4_AND_RUST_VERIFIED` | `identified_witness_violates_irrefl` is the general shape of P2. `irrefl_witness_ne` is P5. `S2_irrefl` is the symmetric irreflexive relation behind P3. | It does not define primitive witness, and it does not prove O1 or O5. |
| DER-02 | DERIVED, `LEAN4_AND_RUST_VERIFIED` | Among 16 relations on `Bool`, four are irreflexive, including the symmetric one. That census is why losing orientation is not losing difference. | The carrier is supplied. |
| OWE-03 | OWED, `SUPPLIED_HOST_ADMISSION` | Symmetry, composition, retention, and cost are named debts on the graph. | This paper does not justify or discharge them. The node still uses the graph's existing word for those debts. |
| OWE-07 | OWED, `OPEN_PROOF_OBLIGATION` | Internal witness acquisition on a supplied carrier is a later operational debt. | O1 is earlier than that carrier. This paper does not replace OWE-07. |
| DER-250 | DERIVED, `LEAN4_AND_RUST_VERIFIED` | No declared observation is distinguished from a policy that reports no separation, under the state and history that theorem assumes. | Those assumptions remain in force. The Mark note does not discharge them. |

`same_local_identity_different_recurrence` in `lean4/IncidenceIdentity.lean` is the existing split between local inequality and recurrence. P8 is a smaller model with the same moral. The incidence note's Lean theorems are not re-checked in this paper's `lake build`. Their axiom table is in that note: `same_local_identity_different_recurrence` is listed with no axioms.

## Owed items that are not new nodes

O1–O32 are missing from the graph on purpose. `original/provenance.json` says `new_nodes` is empty and the authority effect is none. The discussion says it does not amend the graph. Inserting an owed node from this pass would be a self-granted change of that record. The rows stay in `claims.md` until a later amendment is authorized.

The historical registry entry `L57-research-13/notes-mark-peirce` remains `prose_only` / `SKIP`. This paper does not promote it.

## Derivations that were not produced

There is no derivation of Mark II from the glyph `<>`. There is no derivation of Transfer. There is no derivation that the K restriction is forced. There is no derivation that grounding-in-relata is the only spreading premise. The initial response's constraint story is unread as mathematics because `A(S)`, `C`, and "effective" are not defined on a carrier.

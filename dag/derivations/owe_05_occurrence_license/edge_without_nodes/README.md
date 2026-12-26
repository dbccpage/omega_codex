# DER-9167 · An edge without nodes

Take one stroke. Within it, two positions can be told apart. Write a second stroke. Does one end of the first meet an end of the second? This derivation shows exactly why every comparison confined to one stroke leaves that question open.

“Without nodes” means the starting syntax takes no type of world occupants and no assignment of its ends to occupants. It costs an occurrence token in a supplied index type, two formal positions per occurrence, and equality of positions. The host spells those positions with Booleans. Exchanging their spellings preserves every local answer. A conventional graph edge on the empty vertex type would require an endpoint in that type, which Lean rules out. [Lean source](../../../../lean4/WitnessedDifference/EdgeWithoutNodes.lean)

| Step | Claim | Terms and cost |
| --- | --- | --- |
| 1 · Write a contrast | The only local question is whether two positions of the **same** occurrence coincide. Both spellings may be exchanged together. Neither spelling is fixed by exchange. | Supply the occurrence and the two-position rule. A first end would require an additional choice. The formal token supplies no evidence that an event happened. |
| 2 · Interpret it | Every filling that keeps the local ends distinct reproduces all the local answers. Even a single occurrence rules out a filling on an empty vertex type. | To interpret the syntax, supply a type of occupants and a filling of the ports in it. Require local distinctness for agreement. Mapping both ports to the unique occupant of a singleton makes the unequal-port answer fail. |
| 3 · Compare two strokes | A path on three occupants and two disjoint edges on four give identical answers to every local question. They disagree on whether there is any common end. | Supply the two occurrence indices. The occupant names in the next table belong only to the two comparison models. |
| 4 · Test for a junction | No predicate of the full local answer table can classify touching correctly in both models. | To assert touching in a filling, supply a position from each occurrence and an equality of their occupants. With declared links, DER-9140 also checks whether the resulting equalities preserve local distinction. |

| Completion | First stroke | Second stroke | Within either stroke | Common occupant |
| --- | --- | --- | --- | --- |
| Path | 0, 1 | 1, 2 | Equal exactly at matching positions | Only 1 |
| Disjoint | (A, 0), (A, 1) | (B, 0), (B, 1) | Equal exactly at matching positions | None |

In the path, only the second position of the first stroke and the first position of the second stroke coincide. In the disjoint filling, equality would force the distinct occurrence tags A and B to agree. Any predicate receives the very same local answer table in both models and therefore cannot classify both correctly. The proof quantifies over arbitrary predicates, including ones with access to every entry at once. [Incidence and quotient owner, DER-9140](../../../../lean4/IncidenceIdentity.lean)

## Where this leaves OWE-05

Genesis already proved that a witnessed irreflexive relation has distinct ends on a supplied carrier. Unpointed adds a partner and coverage by one orbit. The syntax here uses local distinction as input and supplies neither a carrier of participants nor coverage of one. Receiving the bytes of `<>` still leaves open which occupants the parties mean and what justifies coverage. Even a demonstrated junction between two strokes would answer a different question. [Original Genesis proof, August 12, 2026](https://github.com/dbccpage/19L57G1/blob/fe2c96fd853aa90f55adaeb26c8dfb06d1a98413/lean4/Derivation/PrimDiff.lean#L40-L60) · [Unpointed](../../../../fm/lean/Aleph/0.0.2.5.0.UnnamedStructure.lean) · [Receipt and coverage counterexamples](../mark_byte_positions.md)

Fugu Ultra v2 proposed bound ports and the disjoint-versus-touching comparison in OWE-05 consultation 19 (`resp-823bb86505cf`). The Lean result formalizes that comparison in the local equality language above. The occurrence index, binary arity and local equality rule are explicit inputs. Minimality among possible languages and an origin for any occurrence remain open.

## Replay

From the repository root with the pinned Lean 4.33.0 toolchain, run

```sh
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.EdgeWithoutNodes --verify-receipt
```

| Theorems | Reported dependencies |
| --- | --- |
| `exchange_preserves_answer`, `no_exchange_fixed_port`, `reading_iff_answer`, `no_empty_filling`, `disjoint_has_no_junction` | None |
| `path_has_one_junction` | `propext` |
| `no_local_junction_classifier` | `propext`, `Quot.sound` |

The native census binds all seven declarations to their source, import closure and scoped Lake project. [Lean receipt](lean.json)

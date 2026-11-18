# DER-10604 · Test civ slice 2: identity across presentations

Follows [DER-10603](der_10603_witness_independence.md). Open remainder: OWE-8036.
Companion: [DER-13002](../12_reasoning/der_13002_report_descent.md).

Writing "S1" twice carries an identification across descriptions; "the same astronaut" is a
richer one; "he lived forty years" adds a reconstruction with its own calibration. Here an
identification is a claim with listed terms that the parties check alike.

| Piece | Where |
|---|---|
| Lean, 6 theorems, no imports | `lean4/CognitiveWarfare/TestCiv/IdentityAcrossPresentations.lean` |
| Rust twin (typed refusals, key candidates) | `code/cognitive_warfare/src/identity_across_presentations.rs` |
| Rust tests (fixtures, 243 key tables) | `code/cognitive_warfare/tests/identity_across_presentations.rs` |

A candidate identification is a partial map `Fin a → Option (Fin b)`. Its terms: partial
injection; an invariant key; relations on a preservation list; a changing feature with a
stated update relation (equal features everywhere would forbid aging by stipulation).

- `key_injective_unique`: an injective later key decides the identification.
- `key_partial_injection`: an injective earlier key makes a key-preserving map injective.
- `mistaken_identity`: two later participants with the astronaut's key give two different
  key-preserving identifications.
- `false_account_refused`: against one common tally of 2, the forty-year account fails.
- `honest_account_accepted`: per-participant tallies 2 and 40 accept both continuations; the
  comparison between them is the further datum the separations never carried.

The Rust `check` returns the first broken term (`Dangling`, `NotInjective`, `KeyChanged`,
`RelationChanged`, `UpdateBroken`), so an engine can refuse rather than drop. Owed (OWE-8036):
which keys and updates a civ adopts, and how recognition, memories, clock records and
accounts combine as evidence, with DER-10603 origin counts so repeated accounts count once.

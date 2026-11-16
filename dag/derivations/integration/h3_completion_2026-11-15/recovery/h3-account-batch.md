# Checked accounts for eleven archive seeds

Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Core Lean only. No Mathlib. These modules are Lake roots. They are not DAG nodes.
Seventeenth is `recovery=full` by the DER-503 refutation. No other `derivations.tsv` row is `recovery=full`.

`lake build` of the eleven `WitnessedDifference.H3Account*` modules completed.
`cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g10 --test h3_accounts` passed 10 tests.
Headline axioms are `propext` and `Quot.sound` only, or none. There is no `sorryAx` and no `Classical.choice`.

| Seed | Module | Task, class, and cost | What remains unnamed |
| --- | --- | --- | --- |
| seventh | `H3AccountSeventh` | Reach `n` terms and `m` assertions from empty. Class: the four seventh changes. Cost: number of changes. Minimum `n + m` when the state is empty or has a term. | The rest of `Seventh/*.lean`. |
| eleventh | `H3AccountEleventh` | One writing of two terms. Class: writings against identification. Cost: labeled size. Collision on `r` does not decide `s`. | `Rename.lean` and the ninth-state quotient. |
| twelfth | `H3AccountTwelfth` | Return from a recorded one-term result. Class: the four changes. Cost: number of changes. No length clears the record. | `Rename.lean` and `State.lean`. |
| thirteenth | `H3AccountThirteenth` | Tell `0 r 1` from `0 s 1` after the coarser sum. Class: finer writings. Cost: terms plus coarser multiplicity. | The ninth-state quotient. |
| fourteenth | `H3AccountFourteenth` | Reach the one-term removal leftover. Class: tagged fourteenth changes. Cost: number of changes. Addition tag costs 1. Removal tag costs 3, and the size is 1. | The two-relation census. |
| fifteenth | `H3AccountFifteenth` | Reach the admitted one-term result. Class: four changes plus recording admission. Cost: number of acts. Unadmitted costs 1. Admitted costs 2. | `Rename.lean`. |
| eighteenth | `H3AccountEighteenth` | Separate three writings, and separate the next index from an unbounded letter supply. Class: written states and injections. Cost: distinctness. | The 137 and 69 census. |
| nineteenth | `H3AccountNineteenth` | Reach one term. Class: the four nineteenth changes. Cost: number of changes. None attains it. The pair rewrite keeps three terms. | The 68-result census. |
| twentieth | `H3AccountTwentieth` | Compare `addedCount` with the round. Class: remove `arb`, then identify. Cost: the round. Cleared is 1 change and `-1`. One term is 2 changes and `-2`. | The order-invariance census. |
| twenty-first | `H3AccountTwentyfirst` | Perform the identification in what is given. Class: add, remove, and legal identification. Cost: performed changes. The identification is refused. The other two continue. | The refusing closure against the base exploration. |
| twenty-fifth | `H3AccountTwentyfifth` | Decide an exact gradient by basepoint around-sums. Class: triples through term 0. Cost: `C(n - 1, 2)`. A dropped triple misses its spike. | Blindness on the integer tables, and `Map.lean`, `Record.lean`, `Rename.lean`. |

Seeds still without a passing account of the named gap: base, second, third, fourth, eighth, ninth, sixteenth's Lean totals map, twenty-second, twenty-third, and twenty-fourth. Fifth, sixth, tenth, and the seventeenth refutation remain the earlier checked accounts. Tenth still does not carry `Rename.lean`.

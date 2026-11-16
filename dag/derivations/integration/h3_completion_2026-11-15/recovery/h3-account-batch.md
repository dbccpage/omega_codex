# Checked accounts for eleven archive seeds

Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Core Lean only. No Mathlib.
Fragment files for these seeds are not Lake roots and not DAG nodes. They have no receipt.
The node below is the registered carrier.
Fifteen blocking rows of `derivations.tsv` are `recovery=full`. Ten stay `partial`: base, second, third, fourth, fifth, sixth, eighth, sixteenth, twentythird, and twentyfifth. Seventeenth is `recovery=full` by the DER-503 refutation.

`cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g10 --test h3_accounts` passed 10 tests.

| Seed | Node | Task, class, and cost | What remains unnamed |
| --- | --- | --- | --- |
| seventh | DER-9309 | Reach `n` terms and `m` assertions from empty. Class: the four seventh changes. Cost: number of changes. Minimum `n + m` when the state is empty or has a term. | The rest of `Seventh/*.lean`. |
| eleventh | DER-9313 | One writing of two terms. Class: writings against identification. Cost: labeled size. Collision on `r` does not decide `s`. | `Rename.lean` and the ninth-state quotient. |
| twelfth | DER-9314 | Return from a recorded one-term result. Class: the four changes. Cost: number of changes. No length clears the record. | `Rename.lean` and `State.lean`. |
| thirteenth | DER-9315 | Tell `0 r 1` from `0 s 1` after the coarser sum. Class: finer writings. Cost: terms plus coarser multiplicity. | The ninth-state quotient. |
| fourteenth | DER-9316 | Reach the one-term removal leftover. Class: tagged fourteenth changes. Cost: number of changes. Addition tag costs 1. Removal tag costs 3, and the size is 1. | The two-relation census. |
| fifteenth | DER-9317 | Reach the admitted one-term result. Class: four changes plus recording admission. Cost: number of acts. Unadmitted costs 1. Admitted costs 2. | `Rename.lean`. |
| eighteenth | DER-9319 | Separate three writings, and separate the next index from an unbounded letter supply. Class: written states and injections. Cost: distinctness. | The 137 and 69 census. |
| nineteenth | DER-9320 | Reach one term. Class: the four nineteenth changes. Cost: number of changes. None attains it. The pair rewrite keeps three terms. | The 68-result census. |
| twentieth | DER-9321 | Compare `addedCount` with the round. Class: remove `arb`, then identify. Cost: the round. Cleared is 1 change and `-1`. One term is 2 changes and `-2`. | The order-invariance census. |
| twenty-first | DER-9322 | Perform the identification in what is given. Class: add, remove, and legal identification. Cost: performed changes. The identification is refused. The other two continue. | The refusing closure against the base exploration. |
| twenty-fifth | DER-9326 | Decide an exact gradient by basepoint around-sums. Class: triples through term 0. Cost: `C(n - 1, 2)`. A dropped triple misses its spike. | Blindness on the integer tables, and `Map.lean`, `Record.lean`, `Rename.lean`. |

Seeds whose account still leaves a clause open: base, second, third, fourth, fifth, sixth, eighth, sixteenth, twentythird, and twentyfifth. Fifth, sixth, and tenth remain the earlier checked accounts in `checked-accounts.md`. Tenth is `recovery=full` and does not restate `Rename.lean`. The seventeenth refutation is DER-503.

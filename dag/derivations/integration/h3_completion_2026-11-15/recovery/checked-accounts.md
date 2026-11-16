# Checked seed accounts

The registered carriers below are the discharge nodes and DER-503. Fragment files for these seeds are not Lake roots and not DAG nodes. The Rust checks were run with `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g10`.

| Seed | Node | Theorem | Task | Comparison class | Cost | Axioms |
|---|---|---|---|---|---|---|
| fifth | DER-9307 `H3DischargeFifth` | `cleared_minimum` | reach the one-term state with nothing asserted from `a b; arb` | fifth-seed changes (`isStep5`) | number of changes; minimum 2, equal to `cost5` gap | propext, Quot.sound |
| sixth | DER-9308 `H3DischargeSixth` | `one_change_reaches_loopState` | reach `loopState 1` from `givenA` | four sixth-seed changes | number of changes; minimum 1 | none |
| sixth | same | `fifth_potential_differs_on_loop` | the same reach | the same sequences | the fifth potential is not a lower bound | none |
| tenth | DER-9312 `H3DischargeTenth` | `clearable_minimum` | reach the one-term state tagged clearable | five tagged changes of the C-L2 fragment | number of changes; minimum 3; nothing-left tag costs 1 | propext, Quot.sound |
| seventeenth | DER-503 `Owe41Counterexample` | `owe41_as_worded_false` | OWE-41's claimed attainment | loop-free well-formed targets with `a = 0` and `b ∈ {0, 1}` | number of changes in `Reach17` | propext, Quot.sound |

`owe41_as_worded_false` on DER-503 is the seventeenth account. It does not establish OWE-41.

Rust, all passing on this slice:

- `h3_seed_fifth` walks fifth changes and checks the computed length against the computed `cost5` gap.
- `h3_seed_sixth` enumerates the sixth ledger totals and the direct identify costs.
- `h3_seed_tenth` walks the five tagged changes.
- `h3_seed_sixteenth` runs `carrying_census(3, 5, 2)` and checks the computed pair count `167 * 167 = 27889`.

Sources are the pin `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, named in each module. Seventeenth is `recovery=full`: the DAG node DER-503, the claim ledger, and the change log name the refutation. Fifth and sixth in this note stay partial. Tenth is `recovery=full`. The other seed drafts are not part of this slice.

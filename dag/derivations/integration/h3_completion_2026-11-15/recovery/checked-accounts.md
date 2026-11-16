# Checked seed accounts

These four Lean modules are Lake roots and built on Lean 4.33.0 core. The Rust checks below were run with `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g10`.

| Seed | Module | Theorem | Task | Comparison class | Cost | Axioms |
|---|---|---|---|---|---|---|
| fifth | `WitnessedDifference.H3SeedFifth` | `cleared_minimum` | reach the one-term state with nothing asserted from `a b; arb` | fifth-seed changes (`isStep5`) | number of changes; minimum 2, equal to `cost5` gap | propext, Quot.sound |
| sixth | `WitnessedDifference.H3SeedSixth` | `merged_loop_minimum` | reach `loopState 1` from `givenA` | four sixth-seed changes | number of changes; minimum 1 | none |
| sixth | same | `fifth_potential_not_lower_bound` | the same reach | the same sequences | the fifth potential is not a lower bound | none |
| tenth | `WitnessedDifference.H3SeedTenth` | `clearable_minimum` | reach the one-term state tagged clearable | five tagged changes of the C-L2 fragment | number of changes; minimum 3; nothing-left tag costs 1 | propext, Quot.sound |
| seventeenth | `WitnessedDifference.H3SeedSeventeenth` | `seventeenth_attainment_refuted` | OWE-41's claimed attainment | loop-free well-formed targets with `a = 0` and `b ∈ {0, 1}` | number of changes in `Reach17` | propext, Quot.sound |

`seventeenth_attainment_refuted` is `Owe41Counterexample.owe41_as_worded_false` (DER-503). It does not prove OWE-41.

Rust, all passing on this slice:

- `h3_seed_fifth` walks fifth changes and checks the computed length against the computed `cost5` gap.
- `h3_seed_sixth` enumerates the sixth ledger totals and the direct identify costs.
- `h3_seed_tenth` walks the five tagged changes.
- `h3_seed_sixteenth` runs `carrying_census(3, 5, 2)` and checks the computed pair count `167 * 167 = 27889`.

Sources are the pin `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, named in each module. Seventeenth is `recovery=full`: the DAG node DER-503, the claim ledger, and the change log name the refutation. Fifth, sixth, and tenth in this note stay partial. The other seed drafts are not part of this slice.

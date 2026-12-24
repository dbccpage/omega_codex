# C6 statement mutations

Lean 4.33.0 compiled all eight refutations in [Mutants.lean](../../../../../../fm/lean/ProofChecks/Research/UnnamedStructure/C6/Mutants.lean).
Assigning the original theorems to the corresponding `Mnn` statements
in a scratch file returned exit 1 with exactly eight type mismatches.

| Mutant | Original | False amendment and witness |
|---|---|---|
| M01 | bool_orientation_is_d2 | Select true and require the same designated first end. |
| M02 | d2_initial_rebuilt | Deny pointed initiality at the rebuilt object. |
| M03 | oriented_local_iff_decidable_eq | Drop the single-orbit hypothesis. Equality is decidable on the one-point loop, which fails the local bill. |
| M04 | selection_rebuilds_local | Require the chosen end to be its own partner. |
| M05 | ne_forced_rebuilt | Drop irreflexivity. The one-point loop has equal designated ends. |
| M06 | bill_leaves_open_from_pair | Assert that the bill excludes a third place. The Option extension refutes it. |
| M07 | floor_supply_iff_pair_embeds | Require the embedding into Unit. |
| M08 | floor_supply_iff_bool_embeds_rebuilt | Use Unit as the domain of the embedding. Unit would then admit an irreflexive related pair. |

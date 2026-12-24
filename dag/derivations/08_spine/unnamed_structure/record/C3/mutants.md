# C3 statement mutations

Lean 4.33.0 compiled all eight refutations in [Mutants.lean](../../../../../../fm/lean/ProofChecks/Research/UnnamedStructure/C3/Mutants.lean).
Assigning the eight original theorems to the corresponding `Mnn` statements
in a scratch file returned exit 1 with eight type mismatches.

| Mutant | Original | False amendment and witness |
|---|---|---|
| M01 | same_equivalence | Drop cotransitivity. Use the two disjoint Boolean pairs. |
| M02 | same_can_fail_transitivity | Move the failure of transitivity to Unit. |
| M03 | tight_pair_gives_ends | Claim a free partner on Unit in place of the conditional result. |
| M04 | single_orbit_apart | Deny cotransitivity of the Boolean graph. |
| M05 | observer_cotransitivity_price | Require every relation on the three-point carrier to be cotransitive. The ordered single pair refutes it. |
| M06 | restricted_forcing_can_be_stronger | Remove the catalogue restriction from the no-third-place conclusion. |
| M07 | relative_unique_map_class | Deny uniqueness in the singleton Boolean catalogue. |
| M08 | distinction_at_type_level | Identify all points of the stated subtype of Type. |

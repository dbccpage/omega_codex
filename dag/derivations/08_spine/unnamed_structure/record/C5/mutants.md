# C5 statement mutations

Lean 4.33.0 compiled the six refutations in [Mutants.lean](../../../../../../fm/lean/ProofChecks/Research/UnnamedStructure/C5/Mutants.lean).
A scratch assignment of each original theorem to its mutated type returned
exit 1 with six type mismatches.

| Mutant | Original | False amendment and witness |
|---|---|---|
| M01 | sum_models_pair | Replace the Boolean target by Unit. The two sum tags contradict a left inverse. |
| M02 | inductive_models_pair | Deny the option isomorphism. |
| M03 | prop_iso_iff_readout | Use Unit as a separating readout target. False and True refute injectivity. |
| M04 | prop_readout_of_unique_choice | Make the separating readout constant. |
| M05 | checker_realizes_pair | Deny the accepted fibre is inhabited. |
| M06 | checker_distinguishes_inputs | Require identical verdicts for the accepted and refused words. |

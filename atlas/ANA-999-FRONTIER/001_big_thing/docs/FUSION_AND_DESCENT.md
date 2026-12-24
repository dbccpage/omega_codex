# Fusion selection and Frobenius descent

**AuthorityEffect:** None.

## Fusion

`ROUND_TRIP_CONTRACT.md` records a deformed coordinate algebra whose automorphism group is `S_196884`. That algebra meets the listed numerical and algebraic demands in the contract and is not the Monster. This note does not supply the Griess algebra. Competing local fusion rules are an investigation, not a selection theorem. The symmetry filtration in `lean/SymmetryRefinement.lean` shows that a new relation can delete an automorphism. It does not show that iterating that step arrives at the Monster.

## Descent

`lean/FiniteFrobenius.lean` is a local obstruction. The carrier is the same nine-element set. `Φ₁` and `Φ₂` are both invertible, and no surjective additive map intertwines them. A global compatibility condition that identified the two maps would erase a distinction the local comparison still sees. Importing this example into a descent statement does not create a global shtuka.

Both files are Init-only and sit outside `AlephMonster/`.

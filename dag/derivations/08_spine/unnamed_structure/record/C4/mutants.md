# C4 statement mutations

Lean 4.33.0 compiled all 19 refutations in [Mutants.lean](../../../../../../fm/lean/ProofChecks/Research/UnnamedStructure/C4/Mutants.lean).
Assigning all the original theorems to the corresponding `Mnn` types in a scratch
file returned exit 1 with exactly 19 type mismatches.

| Mutant | Original | False amendment and witness |
|---|---|---|
| M01 | no_internal_half_exchange | Allow a square root on Bool itself. |
| M02 | four_point_half_exchange | Require the square of the cycle to fix the embedded pair pointwise. |
| M03 | half_exchange_needs_four | Drop the extension hypotheses and require four distinct points of Unit. |
| M04 | antisymmetric_square | Drop the off-diagonal equation and take both coordinates zero over Int. |
| M05 | scalar_half_exchange_requires_root | Replace the square equations by the identity matrix test. |
| M06 | scalar_half_exchange_of_root | Drop the scalar-root admission and demand the two entries over Int. |
| M07 | field_half_exchange_iff | Assert existence without the root price over the rational comparison, in the scale-one integer subcase. |
| M08 | gaussian_half_exchange | Erase denominator scale and require a square equal to the unscaled swap. |
| M09 | diagonal_retract | Swap the two recovered coordinates. The concentrated mass detects it. |
| M10 | sign_average_gives_retraction | Replace the dephased matrix by the input. The imaginary off-diagonal differs. |
| M11 | phase_lost | Identify the two full numerators with equal diagonals. |
| M12 | no_full_recovery_from_retraction | Require a left inverse for the diagonal retraction itself. |
| M13 | classical_iff_glues | Require the triangle to satisfy the global compatibility predicate. |
| M14 | one_context_recovers | Replace the section object by Unit. A left inverse would identify the two ends. |
| M15 | two_contexts_glue | Drop overlap support matching. Constant and opposite restrictions from Unit refute it. |
| M16 | two_pair_presheaf_glues | Add a second overlap with conflicting restriction. |
| M17 | specker_no_section | Keep the triangle and replace every restriction with identity, then assert nonexistence again. |
| M18 | specker_no_nonnegative_extension | Drop nonnegativity. DER-116 gives the signed extension. |
| M19 | two_binary_tables_glue | Drop overlap-marginal agreement. The zero left table and all-one right table cannot be marginals of the same joint table. |

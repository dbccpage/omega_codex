# LGGR III Lean claim map

[LGGRIII.lean](../lean4/LGGRIII.lean) uses Lean 4.35.0 with no local imports.
From the paper directory run `lean -DwarningAsError=true lean4/LGGRIII.lean`.
The [dependency report](lean_axioms.txt) covers 68 named public declarations,
including 41 theorems. Seventeen theorems use no axioms. The others use
subsets of `propext`, `Classical.choice` and `Quot.sound`. Private helpers and
anonymous examples are excluded from this count.

All declaration names below belong to namespace `LGGR3`. The claim IDs
follow the [paper ledger](../paper_claim_ledger.md).

| Claim | Lean evidence | Scope and counterexamples |
|---|---|---|
| C01 | `defect`, `unrestricted_defect` | The integer formula can take any integer value without the binary restrictions. |
| C02–C03 | `defect_range`, `binary_signs`, `local_green_global_red`, `zero_includes_joint_rejection` | The three sign interpretations are exact for bits. Only (1,1,0) gives −1. Zero includes joint rejection. |
| C04 | `global_sub_local_eq_defect_sum` | Finite sums with repetitions, including the empty list. Rates require a positive denominator. |
| C05 | `binary_defect_cancellation`, `weighted_disagreement_zero_iff`, `zero_weight_can_hide_disagreement` | Opposite signs can cancel. A zero sum of absolute defects with natural weights guarantees agreement on the positive-weight support. |
| C06 | `phone_totals` | The five Volume III records give totals (1,3,−2). This fixture differs from Volume I in rows 4 and 5. |
| C07 | `factorized_integer_kernel_has_zero_residual`, `permuted_integer_kernel_has_zero_residual`, `zero_residual_does_not_force_products` | A permutation of the product list suffices. Equal sums alone do not imply that permutation. The path bijection and real exponential kernel are outside the integer proof. |
| C08 | `quotient_descent_iff`, `quotient_evaluator_constant` | Constancy on classes is equivalent to existence of a unique Boolean decoder on the quotient of any setoid. |
| C09 | `quotient_evaluator_obstruction`, `quotient_obstruction_has_a_witness`, `defect_eq_iff_global_eq`, `mixed_global_with_constant_defect` | Mixing blocks descent of that evaluator. The signed defect can remain constant if the local product changes too. |
| C10 | `six_roles`, `roles_exact` | The declared list has length six, covers the role type and has no duplicates. Role meanings and context validation remain external. |
| C11 | `observer_weights_can_change_a_score`, `observer_score_eq_iff` | At fixed integer residual the scores agree exactly when weights agree or the residual is zero. |
| C12 | `fixed_observation_preserves_defect`, `defect_transport`, `verdicts_do_not_identify_records` | Preserving all verdicts preserves the defect. Distinct records can share verdicts and different triples can share a defect. |
| C13 | Scope | No cochain complex is asserted. |
| C14 | `varying_output_can_be_always_wrong` | Boolean negation varies and fails the identity task on both inputs. The positive task-specific adequacy obligation remains open. |
| C15 | Interpretation | No equivalence of the compared theories is claimed. |

## Transport and byte order in §2.1

* `transport_exists_iff` and `invertible_transport_iff` concern realized
  images. The construction selects representatives using classical choice.
  `equal_fibers_do_not_validate_chosen_transport` uses two identity
  encodings and a proposed negation to refute the fixed-map reading.
* `direct_agreement_iff` and `transport_repairs` are arithmetic identities
  on naturals. `unbounded_digits_collide` explains the digit bounds.
  `read_encode`, `encode_read` and `readLittle_injective` handle bounded inputs.
* `direct_pass_iff` characterizes the complete list of direct successes.
  `byte_order_counts` proves it contains 256 distinct words out of 65,536
  and checks the failure fraction by cross multiplication.
  `byte_transport_roundtrip` proves success after reversal on every word.

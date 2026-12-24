# Review statement mutations

[ReviewMutants.lean](../../../../../../fm/lean/ProofChecks/Research/UnnamedStructure/C6/ReviewMutants.lean) gives a proof of falsity for each
amended statement. The combined replay checks the proofs and asks Lean
to accept the original declaration at each amended type. All 18
assignments must be rejected with a type mismatch.

| Case | Declaration | False amendment and witness |
|---|---|---|
| M01 | bool_graph_iff_s2 | Replace the symmetric relation with D2. The reverse Boolean pair distinguishes them. |
| M02 | free_single_orbit_is_involutive | Drop the single-orbit condition. The four-cycle has no fixed point and its square moves a point. |
| M03 | occurrence_independent | Require distinct occurrence classes after swapping the Boolean representatives. |
| M04 | occurrence_roundtrips | Replace the returned partner by one that fixes false. |
| M05 | maps_to_bool_iff_decidable | Allow a map into the Boolean object to identify both ends of a Boolean source. |
| M06 | cotransitive_pair_can_fail_tightness | Assert tightness for the cotransitive example. |
| M07 | pr_table_support | Erase the parity change in the 11 context. |
| M08 | pr_table_matching_overlap | Double the one-bit marginal at an overlap. |
| M09 | pr_no_section | Assert a global assignment of the PR support. |
| M10 | triangle_can_glue | Deny a section on the triangle with identity restrictions. |
| M11 | half_exchange_on_four | Require the original two-element carrier to suffice. |
| M12 | prop_readout_iff_unique_choice | Require a decoder that identifies the two proposition values and also returns False and True respectively. |
| M13 | checker_image_iso | Replace Bool by Unit. The distinct image values preclude a left inverse. |
| M14 | checker_image_receives | Replace the verifier by the constant refusal. There is no preimage for acceptance. |
| M15 | checker_encoded_verdicts | Demand acceptance of the encoded valid moves with the wrong target. |
| M16 | per_object_orientation_iff_unique_choice_bool | Widen the isolated target to include the one-point reflexive loop. The local bill needs distinct readouts at its two designated ends. |
| M17 | retraction_loses_imaginary_coherence | Require a diagonal retraction that preserves the imaginary off-diagonal entry on its fibres. The included diagonal of the image collides with the coherent input. |
| M18 | pr_overlap_is_shared | Use the first setting alone to choose whose value is shared. The 00-to-01 overlap shares the first party setting. |

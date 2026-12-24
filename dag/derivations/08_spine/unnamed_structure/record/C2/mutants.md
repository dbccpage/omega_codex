# C2 statement mutations

Lean 4.33.0 compiled all 15 refutations in [Mutants.lean](../../../../../../fm/lean/ProofChecks/Research/UnnamedStructure/C2/Mutants.lean).
A scratch file then assigned each original theorem to the corresponding `Mnn` type.
Lean exited 1 with exactly 15 type mismatches. The compiled refutations show that
the amended statements are false independently of assignment failure.

| Mutant | Original | False amendment and witness |
|---|---|---|
| M01 | occurrence_forgets_labels | Require different classes after swapping the Boolean presentation. |
| M02 | occurrence_iff_ends | Claim existence of the involution on Unit. |
| M03 | relation_iff_ends | Allow the empty relation on Bool to be a full partner graph. |
| M04 | unique_occurrence | Give the Boolean occurrence quotient two distinct elements. |
| M05 | raw_maps_not_unique | Require one raw map to the Boolean object. |
| M06 | unique_map_class | Require two classes after quotienting the endomaps. |
| M07 | no_invariant_selection | Require a swap-invariant selection. |
| M08 | orient_initial | Deny initiality after orienting the Boolean object at false. |
| M09 | oriented_iso_oneOcc | Deny the isomorphism with the orientation at true. |
| M10 | extraction_iff_binary_selection | Require the two extracted coordinates to agree. The Boolean partner graph refutes it. |
| M11 | binary_selection_implies_unique_choice | Claim a selector even on a Unit-indexed empty fibre. |
| M12 | partner_supported | Claim full directed support after deleting the reverse pair. |
| M13 | rehouse_partner | Drop injectivity. Collapse both ends to Unit. |
| M14 | iso_bool | Replace the Boolean carrier by Unit even for a left inverse. |
| M15 | selection_orients | Claim irreflexivity survives replacing the oriented relation by the full relation. |

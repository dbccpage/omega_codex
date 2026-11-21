# OWE-08 — which terms distinguish the two lifts and the two boards?

At Omega revision `447152ae177badf34cf890346231051eee4df7b0`, DER-16040 gives both counterexamples. Two existing operations give more specific tests. The C4 shared-setting rule selects the sheet lift on its four contexts. DER-25's left-end stick tests all ten logical addresses on consecutive windows if the three probes can read that specimen on one board. The source of each *if* matters for OWE-08. [Original counterexamples](visible_trace_and_component_gluing.md) · [Lean proofs and controls](../../../lean4/WitnessedDifference/ProbeAndLiftSelection.lean)

## Which setting survives a handoff?

The C4 context cover has two binary settings `(x,y)`. When they agree, a handoff keeps the first setting and changes the second. When they differ, it keeps the second and changes the first. This one-step test uniquely determines the successor `(y,!x)`. The original `pr_overlap_is_shared` checks the selected cover. The converse here proves uniqueness among arbitrary successors. [C4 context cover](../../../lean4/research/unnamed_structure/C4/ContextualModels.lean)

Read the visible bit as `x XOR y` and the sheet as `x`. These coordinates are invertible. Starting at `00`, the cover visits `00 → 01 → 11 → 10 → 00`. The trivial lift visits `00 → 01 → 00`. Both show the same alternating parity indefinitely. At `01` the trivial lift changes the second setting again, which violates the cover's requirement to keep it there. The Lean equivalence `followsCover f ↔ f = step4Sheet` holds for every lift in these coordinates. In particular the two-step distinction follows from a rule about a *single* handoff. Its provenance is the specified context cover. DER-25 supplies the visible counterpart law, which both lifts satisfy. [Lift characterization](../../../lean4/ProfilePreorderAndGenerator.lean) · [All-horizon result](../../../lean4/WitnessedDifference/TraceAndGluing.lean)

The exclusion survives a change of coordinates. For any state space, transition `f`, and readout carrying the handoff, `read(s) = (x,y)` implies `read(f(f(s))) = (!x,!y)`. Even a many-to-one readout must distinguish those two states. The trivial lift returns to the identical state, so it cannot carry this handoff under any readout.

## One specimen across three probes

Compare allocations of three straight, equally oriented, consecutive three-slot windows with distinct starts and one separate anchor. The cost is the number of physical Boolean slots. DER-25 supplies the local specimen `stick3Left = (1,0,0)`. Ask whether **one board** shows it in every window. This is the reconstruction's factorization test applied to that specimen. [Stick configurations](../../../lean4/ProfilePreorderAndGenerator.lean) · [Descent through a presentation](../../../lean4/WitnessedDifference/Descent.lean)

If two windows overlap, the later start falls at offset 1 or 2 of the earlier window. The specimen requires the same physical bit to be 1 at the later start and 0 in the earlier window. Hence all nine positions are distinct. Together with the separate anchor this gives ten distinct addresses. DER-16040 then realizes every Boolean labeling. Conversely, independent writes realize the shared specimen. The layout starting at 0, 3, and 6 with anchor 9 attains the minimum. Here a write means existence of a board with the requested labels. [Independent writes and the slot bound](../../../lean4/WitnessedDifference/TraceAndGluing.lean)

On the six-slot board, each probe can show the specimen separately. Slot 1 is the explicit conflict when the first two read it together. A single board map reversing each **named** window also fails there. It would have to send slot 1 to both 1 and 3. For arbitrary starts, a shared slot `s = a+t = b+u` would need the same reflected address `2a+2−s = 2b+2−s`, forcing equal starts. DER-25 defines reversal on a single probe. Requiring one board map to implement all three reversals with their probe identities fixed is a further term.

| Control | Result |
|---|---|
| C4 handoff with the six-slot board | The sheet rule holds. The joint endpoint display and named reflection both fail. |
| Trivial lift with the ten-slot board | Both board tests hold. The C4 handoff fails. |
| Reflection may exchange probes | Reversing slots 0 through 4 and fixing anchor 5 exchanges the outer probes on the six-slot board. This is an involution. |
| Ordered triples may be nonconsecutive | The triples `(1,0,2), (3,0,4), (5,0,6)` with anchor 7 pass both board tests. Mark 1, 3, and 5 for the joint display. Swap each pair of endpoints for reflection. All three middle addresses still coincide. |

## Verification and remaining bridge

Pinned Lean 4.33.0 checked the new module against cached project imports with matching sources. Of its 14 public theorems, `setting_coordinates_inverse` uses no axioms. The other thirteen use `propext` and `Quot.sound`. The scoped Lake replay target is `lake build +WitnessedDifference.ProbeAndLiftSelection:olean`.

An independent enumeration of all 16 base-intertwining lift tables found 16 that keep exactly one setting per step, two whose second iterate moves every state, and one that follows C4's named handoff. A second enumeration ordered the three window starts and counted each available anchor separately. Among 124 layouts on six through nine slots, none passed either board test. On ten slots, the same four of 170 passed both. The size bound for arbitrary finite boards follows from the Lean proof.

The primitive rule against identifying a witnessed pair applies to the pair actually supplied. The trivial lift distinguishes consecutive visible partners, and the six-slot allocation distinguishes the three addresses *within* each probe. Neither supplies a witness across the contested pair. The incoming OWE-08 links from DER-03, DER-25, DER-56 and DER-16040 motivate the bridge. DER-22 already takes terms from OWE-08. The remaining questions are whether an upstream handoff carries the shared setting required by C4, and whether the probes can read the same endpoint specimen together on an agreed linear layout. The OWE-08 edge motivates OWE-10. Its finite conclusions and its completion terms are traced in the [OWE-10 follow-up](../08_finite_to_continuum/owe_10_finite_terms.md). [Witness preservation](../../../lean4/PrimitiveDifference.lean) · [DAG](../../derivation_dag.json) · [OWE-10](../08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md)

Both questions have countermodels for N05 and N17–N20. Unique reconstruction of the entire ten-bit board from the ten specified readings would force independent writes. [Proofs from the original terms](owe_08_original_terms.md)

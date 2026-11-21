# OWE-08 — what the original handoff and gluing terms force

Both proposed requirements can fail on the terms traced below. C4 specifies which edge leaves each context. G014 specifies which records glue on its cover. Using that C4 edge for every N20 step, or using the nine probe readings and anchor to determine the entire N19 board, would each settle one part of the bridge. [Lean proofs](../../../lean4/WitnessedDifference/ProbeAndLiftCountermodels.lean) · [Earlier conditional tests](owe_08_probe_and_lift_selection.md)

## The handoff

At Omega revision `447152ae177badf34cf890346231051eee4df7b0`, the source map takes N05 to N20 by adding lifted states and a projection. The primitive pair has a unique distinct partner. In the two-sheet model N20 requires that taking a step and projecting gives that partner. An index for the contexts or the step history, as in OWE-04, places no order on the choice of overlap at the next step. [Source map](../01_pregenesis/foundation_notes/research_map.md#L198) · [Primitive partner](../../../lean4/PrimitiveDifference.lean#L68) · [N20 projection law](../../../lean4/ProfilePreorderAndGenerator.lean#L393)

Take any primitive pair with exchange `swap`. On its two sheets use `F(a,s) = (swap(a),s)`. The projection exchanges the partners, every step changes state, and `F²(a,s) = (a,s)`. The construction commutes with every map of primitive pairs. On the Boolean pair it gives exactly the same visible trace as the four-step lift for every starting state and every horizon. A readout implementing C4's handoff would send its two settings to their complements after two steps. Applying it to the identical state twice would therefore make its first bit equal its own complement. This rules out **every** settings readout for the split lift.

C4 makes the difference observable at context `01`. Its outgoing overlap keeps the second setting and takes `01 → 11`. The split lift takes `00 → 01 → 00`, traversing the same overlap back. Both restrictions on that edge agree for every supported local outcome. Starting on the other sheet similarly traverses `11 ↔ 10`. Thus the split model can perform a shared handoff at every step. Requiring each step to use the designated outgoing overlap forces the four-step lift in the stated coordinates. [Cover and restrictions](../../../lean4/research/unnamed_structure/C4/ContextualModels.lean#L10) · [Uniqueness of the C4 successor](../../../lean4/WitnessedDifference/ProbeAndLiftSelection.lean#L19)

The original G014 handoff also realizes this split model. In its three natural-valued loci encode the two bits as `(b,s,1−b)`. The original frame exchange swaps the outer loci, yielding `(1−b,s,b)`. Transporting the first observer's record gives exactly the second observer's record in the exchanged frame. The middle value survives both handoffs and two exchanges restore the entire state. Both bits can be recovered from the first two loci. [Pinned G014 source](https://github.com/dbccpage/19L57G1/blob/45bb09864f9b52ed5ecf66e977ca81f0ed623de7/research/g014_observer_descent/lean/ObserverDescent.lean#L109)

The visible law gives an exact positive result in the specified coordinates. Put `(x,y) = (s,b XOR s)`, so that `b = x XOR y`. Changing visible partner changes this parity. Of the two settings exactly one therefore changes, and conversely changing exactly one changes the visible partner. C4 further designates *which* setting survives at each context. Its successor `D(x,y) = (y,1−x)` satisfies `D²(x,y) = (1−x,1−y)`. If even one state returns in two steps, a map carrying every step to this successor would equate its first bit with its complement. This applies to the original G014 frame exchange on its whole carrier by `swap13_involutive`, as well as to the four-state example. [Parity and the two-step obstruction](../../../lean4/WitnessedDifference/ProbeAndLiftCountermodels.lean#L24) · [Directed cover](../../../lean4/research/unnamed_structure/C4/ContextualModels.lean#L10)

## The simultaneous readout

The N18 → N19 edge adds the ten slots, reflection and distance. In G014 the two observers read `(v₁,v₂)` and `(v₂,v₃)`. A common state exists exactly when their entries for `v₂` agree. Requesting `(1,0)` from each observer asks for `v₂ = 0` and `v₂ = 1`. Both records occur separately, including within the four states above. G014's original failed-gluing theorem rules out their joint occurrence. [Source map](../01_pregenesis/foundation_notes/research_map.md#L194) · [G014 overlap equations](https://github.com/dbccpage/19L57G1/blob/45bb09864f9b52ed5ecf66e977ca81f0ed623de7/research/g014_observer_descent/lean/ObserverDescent.lean#L64)

Use the actual N19 board `Fin 10 → Bool`, its reversal `i ↦ 9−i`, and its original Hamming and reflection-residual comparisons. Give the three probes windows `012`, `123`, `234`, with anchor 5. Each probe can show any of the eight local patterns with either anchor value. On one board a uniform request `(a,b,c)` across the windows forces `b=a` at slot 1 and `c=b` at slot 2. A constant board realizes either constant triple. Thus exactly `000` and `111` work. In particular the two G014 records above are the first two entries demanded by `100` at starts 0 and 1. [Original rail and comparison specimens](../../../lean4/ProfilePreorderAndGenerator.lean#L296) · [DER-25 local specimen](../../../lean4/ProfilePreorderAndGenerator.lean#L605)

There is an exact test for `100` on the full Boolean board for **any** three ordered triples of addresses. Collect all first addresses in a set P and all middle and last addresses in a set Z. One board shows `100` at all three probes exactly when P and Z are disjoint. A shared member would need both values. When they are disjoint, marking precisely P constructs the board. An extra anchor outside the probes can take either value. Two middle addresses can coincide without spoiling this specimen. On equally oriented consecutive windows with distinct starts, every overlap puts a later start in Z. In that comparison class, requiring the joint specimen separates all nine probe addresses, and the separate anchor brings the minimum to ten Boolean slots. [Exact address test](../../../lean4/WitnessedDifference/ProbeAndLiftCountermodels.lean#L151) · [Consecutive-window bound and converse](../../../lean4/WitnessedDifference/ProbeAndLiftSelection.lean#L187)

Reflection sends the three windows to the opposite end, with starts 7, 6 and 5 when read in increasing order. The proof checks the readout equation for every board and position. Together the two sets of windows cover all ten physical slots. For records of **any** value type, agreement at every shared slot is necessary and sufficient for a unique board on this cover. In the left frame alone, the three windows and anchor cover six slots. Their readings cannot distinguish the all-zero ten-slot board from one marked only at slot 9.

N17 characterizes a natural section over one object by a fixed ordered pair for the specified automorphism. Such a section actually exists on this rail for the observer that distinguishes unequal boards. Reflection fixes both the all-zero and all-one boards, and their raw and reflection-residual distances are both 10. That fixed pair gives a natural section while the joint `100` still fails. [Pinned N17 criterion](https://github.com/dbccpage/19L57G1/blob/45bb09864f9b52ed5ecf66e977ca81f0ed623de7/research/natural_sections/lean/NaturalSections.lean#L52) · [Reconstructed criterion](../../../lean4/WitnessedDifference/NaturalSectionHolonomy.lean#L298)

**What would force `100`.** If those ten readings in one frame uniquely determine *every* ten-bit board, every slot must occur. Otherwise a single mark on a missed slot is invisible. Ten roles covering ten slots must be bijective. Every Boolean labeling can then be written, including `100` at each probe. This proof needs no window geometry. Its physical size and identifying family are both essential here. The very same roles `012 / 123 / 234 / 5` uniquely determine every **six**-bit board, and the slot-1 conflict persists. G014's uniqueness applies to its stipulated cover. The reconstruction does not identify these ten roles as a determining cover of a ten-slot board in one frame. [Determining readings and size](../../../lean4/WitnessedDifference/ProbeAndLiftCountermodels.lean#L183)

The alternatives can be varied independently on the same ten-slot carrier. Windows starting at 0, 3 and 6 realize the joint endpoint by marking 0, 3 and 6. Both this placement and the overlapping placement can use slot 9 as their anchor and can be paired with either lift. DER-22 takes its necessity terms from OWE-08. OWE-08 motivates OWE-10 through a separate DAG edge. OWE-10 carries its own completion terms. [Downstream dependency check](../08_finite_to_continuum/owe_10_finite_terms.md) [DER-22](../01_pregenesis/der_22_slice_ix_ten_stick_residual_and_phase_lift_models.md) · [OWE-10](../08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md) · [DAG](../../derivation_dag.json)

DER-03 preserves the inequality of an already witnessed pair. The split step changes the visible partner, and the three addresses within each window are distinct. Applying that rule to a two-step return or a cross-probe address would require a witness for that pair. DER-56's ten-slot count already takes disjoint probes as a term. [DER-03](../01_pregenesis/der_03_oq_01_rt_03_n16_carrier_bounds_and_symmetry_floor.md) · [DER-56 allocation theorem](../../../lean4/WitnessedDifference/BridgeObligationReductions.lean#L553)

## Verification

The following Lean declarations run after the exact G014 source at `19L57G1@45bb09864f9b52ed5ecf66e977ca81f0ed623de7`, blob `a26d8c80a4a2e9d0f52ad665764db82017255773`.

```lean
namespace G014ObserverDescent

def owe08State (b s : Bool) : CarrierState := ⟨b.toNat, s.toNat, (!b).toNat⟩

theorem owe08_shared_handoff (b s : Bool) :
    swap13 (owe08State b s) = owe08State (!b) s ∧
    pi23 (owe08State (!b) s) = transport_record (pi12 (owe08State b s)) ∧
    ((owe08State b s).v1 != 0) = b ∧ ((owe08State b s).v2 != 0) = s := by
  have exchanged : swap13 (owe08State b s) = owe08State (!b) s := by cases b <;> rfl
  refine ⟨exchanged, ?_, ?_⟩
  · exact (congrArg pi23 exchanged.symm).trans (natural_transport_commutation _)
  · cases b <;> cases s <;> exact ⟨rfl, rfl⟩

theorem owe08_endpoint_overlap :
    pi12 (owe08State true false) = ⟨1,0⟩ ∧ pi23 (owe08State true true) = ⟨1,0⟩ ∧
    ¬ ∃ s, pi12 s = ⟨1,0⟩ ∧ pi23 s = ⟨1,0⟩ :=
  ⟨rfl, rfl, failed_gluing_obstruction ⟨1,0⟩ ⟨1,0⟩ (by decide)⟩

theorem owe08_frame_swap_cannot_follow_c4 :
    ¬ ∃ read : CarrierState → Bool × Bool,
      ∀ s, read (swap13 s) = ((read s).2, !(read s).1) := by
  rintro ⟨read, step⟩
  let s : CarrierState := ⟨1, 0, 0⟩
  have twice := step (swap13 s)
  rw [swap13_involutive s, step s] at twice
  have bit := congrArg Prod.fst twice
  change (read s).1 = !(read s).1 at bit
  cases h : (read s).1 <;> simp [h] at bit

#print axioms owe08_shared_handoff
#print axioms owe08_endpoint_overlap
#print axioms owe08_frame_swap_cannot_follow_c4
end G014ObserverDescent
```

Pinned Lean 4.33.0 checked the three declarations above against the pinned G014 source. The transport and failed-gluing examples use no axioms. The obstruction for the whole frame exchange uses only `propext`.

At Omega `447152ae177badf34cf890346231051eee4df7b0` with this local slice, Lean directly checked `WitnessedDifference.ProbeAndLiftCountermodels` with warnings treated as errors, its compiled local predecessor, and 33 source-matched cached project imports. Of 19 public theorems, three use no axioms, one uses only `propext`, and fifteen use `propext` and `Quot.sound`. The parity equivalence is axiom-free. The two-step-return obstruction and exact address test use `propext` and `Quot.sound`. The scoped Lake target is `lake build +WitnessedDifference.ProbeAndLiftCountermodels:olean`.

An independent enumeration checked all 16 visible-partner lift tables. Every table retained exactly one setting in the parity coordinates, and one followed the designated directed cover in those coordinates. Of all 256 maps from the four split states to the four settings, zero carried the split step to that cover. Across all 1,024 ten-bit boards, each overlapping window showed `100` on 128 boards individually, with zero simultaneous displays. The disjoint windows showed it on two boards, one for each value of the remaining anchor. The reflected and original windows together distinguished all 1,024 boards. A separate enumeration compared the start-address test with direct board search for all 19,683 assignments of nine roles to three slots. They agreed on every assignment, including all 210 that realize the joint specimen.

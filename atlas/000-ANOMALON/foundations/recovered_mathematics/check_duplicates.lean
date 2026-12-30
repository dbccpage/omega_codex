import Recovery

/-! Statements removed when the GLM files were merged, each derived from the
declaration that replaces it. Run with `lake env lean check_duplicates.lean`.
The names in comments are the removed ones. -/
open Recovered RepresentationAndDemand ObstructionAndRepair LocalGlobal
  RetentionAndReconstruction

variable {W R Y : Type}

-- uniform_iff_common
example [Nonempty Y] (r : W → R) (ok : W → Y → Prop) :
    (∃ f : R → Y, ∀ w, ok w (f (r w))) ↔
      ∀ z, (∃ w, r w = z) → ∃ y, ∀ w, r w = z → ok w y :=
  totalDecoder_iff_commonOnFibres r ok

-- t4b_failing_fiber
example [Nonempty Y] (r : W → R) (ok : W → Y → Prop)
    (h : ¬ ∃ f : R → Y, ∀ w, ok w (f (r w))) :
    ∃ z, (∃ w, r w = z) ∧ ¬ ∃ y, ∀ w, r w = z → ok w y := by
  have : ¬ CommonOnFibres r ok := fun c => h ((totalDecoder_iff_commonOnFibres r ok).mpr c)
  simp only [CommonOnFibres, Classical.not_forall] at this
  obtain ⟨z, w, n⟩ := this
  exact ⟨z, w, n⟩

-- pointwise_obstruction_unrepairable
example (ok : W → Y → Prop) (w : W) (h : ∀ y, ¬ ok w y) (r : W → R) :
    ¬ ∃ f : R → Y, ∀ w, ok w (f (r w)) :=
  no_decoder_of_collision r ok (x := w) rfl fun y k => h y k.1

-- observation_obstruction_repairable
example [Nonempty Y] (ok : W → Y → Prop) (h : ∀ w, ∃ y, ok w y) :
    ∃ f : W → Y, ∀ w, ok w (f w) :=
  (totalDecoder_iff_commonOnFibres id ok).mpr fun w _ => (h w).imp fun _ k _ e => by cases e; exact k

-- accept_antitone, sandwich, obstruction_propagates, pmn_partition
example (A : W → Y → Prop) {L F U : W → Prop} (hL : ∀ i, L i → F i) (hU : ∀ i, F i → U i) :
    (∀ y, ObstructionAndRepair.W A U y → ObstructionAndRepair.W A L y) ∧
      ((¬ ∃ y, ObstructionAndRepair.W A L y) → ¬ ∃ y, ObstructionAndRepair.W A F y) :=
  ⟨fun y h => (sandwich A hL hU).2 y ((sandwich A hL hU).1 y h), obstruction_of_superfamily A hL⟩

-- minimal_certificate_private_witnesses, from minimality instead of assumed witnesses
example [Nonempty Y] (A : W → Y → Prop) (J : W → Prop) (h : ObstructionAndRepair.Minimal A J) :
    ∃ f : W → Y, ∀ j k, J j → J k → f j = f k → j = k := by
  classical
  refine ⟨fun k => if hk : J k then (private_witness A h hk).choose else Classical.choice ‹_›,
    fun j k hj hk e => Classical.byContradiction fun ne => ?_⟩
  simp only [hj, hk, dite_true] at e
  exact (private_witness A h hj).choose_spec.1
    (e ▸ (private_witness A h hk).choose_spec.2 j hj ne)

-- no_coarsest_adequate_report, pair*_compatible, no_joint_answer, report*_adequate
example :
    let A := fun x y : Fin 3 => y ≠ x
    ¬ ∃ E, Repair.Joint A E ∧ ∀ S, Repair.Joint A S → ∀ x y, S x y → E x y := by
  intro A h
  exact Repair.pairwise_is_insufficient.2 ((Repair.coarsest_iff A (by decide)).mp h)

-- quantifier_order_separates
example : (∀ w : Bool, ∃ a, a = w) ∧ ¬ ∃ a : Bool, ∀ w, a = w :=
  ⟨fun w => ⟨w, rfl⟩, fun ⟨a, h⟩ => no_decoder_of_collision (fun _ => ()) (fun w a : Bool => a = w)
    (x := false) (x' := true) rfl (by decide) ⟨fun _ => a, h⟩⟩

-- uncovered_pair_defeats_policies
example (d : W → Bool) (q : R → W → Bool) (h h' : W) (hd : d h ≠ d h')
    (hq : ∀ i, q i h = q i h') : ¬ ∃ f : (R → Bool) → Bool, ∀ x, f (fun i => q i x) = d x :=
  no_decoder_of_collision (fun x i => q i x) (fun x y => y = d x) (funext hq)
    fun _ k => hd (k.1.symm.trans k.2)

-- common_repair_without_unique_diagnosis
example := repair_without_identification
-- excludedAnswer_proper_subfamily, excludedAnswer_full_family
example := proper_subfamilies_compatible
-- qImage_inter_subset, qImage_inter_of_saturated, qImage_inter_of_injective, concealment_witness
example := @imageOfInter_sub
example := @Descent.saturated_but_one
example := @preserves_inter_iff_injective
example := Descent.two_unsaturated

-- factors_through_iff_kernel, fl046_no_downstream_repair
example [Nonempty Y] (r : W → R) (d : W → Y) :
    (∃ g : R → Y, ∀ x, g (r x) = d x) ↔ ∀ x y, r x = r y → d x = d y :=
  (totalDecoder_iff_commonOnFibres r fun x y => y = d x).trans (commonOnFibres_singleValued r d)

-- all_boolean_demands_iff_injective
example (r : W → R) := retains_all_bool_demands_iff_injective r
-- fl191_z_indistinguishable, fl191_hadamard_separates
example := Quantum.plus_minus_separated
-- generated2_subset_closed
example := @gen_sub_invariant
-- polarity_antitone
example := @W_antitone

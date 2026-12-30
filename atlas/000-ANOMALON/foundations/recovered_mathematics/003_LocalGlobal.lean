/-!
# Local and global

1. Compressing answers along `q` can hide that there is no common answer.  The gap between
   `q (⋂ A i)` and `⋂ q (A i)` closes when every `A i` is `q`-saturated, and closes for all
   families iff `q` is injective.
2. Pairwise, or even all-proper-subfamily, compatibility does not give joint compatibility.
   The three-criterion instance is already proved in
   `fm/lean/Aleph/WitnessedDifference/ActionSufficiency.lean` (`helly_pairwise_share`,
   `helly_no_common_action`); here: every size, and the hypothesis that does suffice.

No `Classical.choice`.
-/

namespace Recovered.LocalGlobal

universe u v w

section Saturation

variable {I : Type u} {Y : Type v} {Z : Type w} (q : Y → Z) (A : I → Y → Prop) (S : I → Prop)

/-- `z ∈ q (⋂_S A i)`. -/
def ImageOfInter (z : Z) : Prop := ∃ y, (∀ i, S i → A i y) ∧ q y = z

/-- `z ∈ ⋂_S q (A i)`. -/
def InterOfImage (z : Z) : Prop := ∀ i, S i → ∃ y, A i y ∧ q y = z

theorem imageOfInter_sub (z : Z) : ImageOfInter q A S z → InterOfImage q A S z :=
  fun ⟨y, hy, e⟩ i hi => ⟨y, hy i hi, e⟩

/-- The gap, for a nonempty family: every member meets the fibre but the traces have no
common point. -/
theorem gap_iff {i0 : I} (h0 : S i0) (z : Z) :
    (InterOfImage q A S z ∧ ¬ ImageOfInter q A S z) ↔
      (∀ i, S i → ∃ y, A i y ∧ q y = z) ∧ ¬ ∃ y, ∀ i, S i → A i y ∧ q y = z := by
  refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
  · intro ⟨y, hy, e⟩
    exact ⟨y, fun i hi => ⟨hy i hi, e⟩⟩
  · intro ⟨y, hy⟩
    exact ⟨y, fun i hi => (hy i hi).1, (hy i0 h0).2⟩

theorem saturated_image_inter (sat : ∀ i y y', q y = q y' → (A i y ↔ A i y'))
    {i0 : I} (h0 : S i0) (z : Z) : InterOfImage q A S z ↔ ImageOfInter q A S z := by
  refine ⟨fun h => ?_, imageOfInter_sub q A S z⟩
  obtain ⟨y0, _, e0⟩ := h i0 h0
  refine ⟨y0, fun i hi => ?_, e0⟩
  obtain ⟨y, hy, e⟩ := h i hi
  exact (sat i y y0 (e.trans e0.symm)).mp hy

end Saturation

/-- Saturated but empty family: the equality then needs `q` surjective. -/
theorem empty_family_needs_surjective :
    InterOfImage (fun _ : Unit => false) (fun (i : Empty) _ => i.elim) (fun _ => True) true ∧
      ¬ ImageOfInter (fun _ : Unit => false) (fun (i : Empty) _ => i.elim) (fun _ => True) true :=
  ⟨fun i => i.elim, fun ⟨_, _, e⟩ => Bool.false_ne_true e⟩

/-- Preservation of all two-member intersections is exactly injectivity, so saturation
cannot simply be dropped. -/
theorem preserves_inter_iff_injective {Y : Type v} {Z : Type w} (q : Y → Z) :
    (∀ (A : Bool → Y → Prop) z,
        InterOfImage q A (fun _ => True) z → ImageOfInter q A (fun _ => True) z) ↔
      ∀ a b, q a = q b → a = b := by
  constructor
  · intro h a b e
    obtain ⟨y, hy, _⟩ := h (fun t y => y = cond t a b) (q a) fun t _ => by
      cases t
      · exact ⟨b, rfl, e.symm⟩
      · exact ⟨a, rfl, rfl⟩
    exact (hy true trivial).symm.trans (hy false trivial)
  · intro inj A z h
    obtain ⟨y0, _, e0⟩ := h true trivial
    refine ⟨y0, fun t _ => ?_, e0⟩
    obtain ⟨y, hy, e⟩ := h t trivial
    exact inj y y0 (e.trans e0.symm) ▸ hy

/-- Over `n` answers, `n` criteria: every proper subfamily has a common answer, the whole
family has none.  So no fixed local arity certifies joint compatibility. -/
theorem proper_subfamilies_compatible (n : Nat) :
    (∀ S : Fin n → Prop, (∃ k, ¬ S k) → ∃ y : Fin n, ∀ i, S i → y ≠ i) ∧
      ¬ ∃ y : Fin n, ∀ i : Fin n, y ≠ i :=
  ⟨fun _ ⟨k, hk⟩ => ⟨k, fun _ hi e => hk (e ▸ hi)⟩, fun ⟨y, h⟩ => h y rfl⟩

/-- Pairwise compatibility does suffice when each criterion admits at most one answer. -/
theorem joint_of_pairwise_subsingleton {I : Type u} {Y : Type v} (A : I → Y → Prop) (i0 : I)
    (one : ∀ i y y', A i y → A i y' → y = y') (pw : ∀ i j, ∃ y, A i y ∧ A j y) :
    ∃ y, ∀ i, A i y := by
  obtain ⟨y0, h0, _⟩ := pw i0 i0
  refine ⟨y0, fun i => ?_⟩
  obtain ⟨y, hi, h⟩ := pw i i0
  exact one i0 y y0 h h0 ▸ hi

/-- The index must be inhabited. -/
theorem pairwise_subsingleton_needs_index :
    let A : Empty → Empty → Prop := nofun
    (∀ i j, ∃ y, A i y ∧ A j y) ∧
      ¬ ∃ _ : Empty, True :=
  ⟨nofun, nofun⟩

end Recovered.LocalGlobal

#print axioms Recovered.LocalGlobal.imageOfInter_sub
#print axioms Recovered.LocalGlobal.gap_iff
#print axioms Recovered.LocalGlobal.saturated_image_inter
#print axioms Recovered.LocalGlobal.empty_family_needs_surjective
#print axioms Recovered.LocalGlobal.preserves_inter_iff_injective
#print axioms Recovered.LocalGlobal.proper_subfamilies_compatible
#print axioms Recovered.LocalGlobal.joint_of_pairwise_subsingleton
#print axioms Recovered.LocalGlobal.pairwise_subsingleton_needs_index

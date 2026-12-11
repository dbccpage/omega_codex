import Aleph.«1.2.0.0.22.EncounterPerformance»

/-!
# Aleph.«1.2.0.0.51.WarrantHistories»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/WarrantHistories.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.51.WarrantHistories` is a filing address.
-/


/-! How a party's warrant depends on the histories its terms allow. -/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.EncounterPerformance

universe u v w
variable {H : Type u} {E : Type v} {V : Type w}

/-- Restrict or reindex the histories, carrying the view, claim, and current history together. -/
theorem warrantsAt_pullback (map : E → H) {view : H → V} {claim : H → Prop} {e : E}
    (w : WarrantsAt view claim (map e)) :
    WarrantsAt (view ∘ map) (claim ∘ map) e := by
  obtain ⟨accepts, here, sound⟩ := w
  exact ⟨accepts, here, fun k accepted => sound (map k) accepted⟩

/-- A disjoint extension agrees on every old input. Only new histories with the
current view can defeat the warrant. For Witness use the conjunction of act and claim. -/
theorem warrantsAt_sum_iff (view : H ⊕ E → V) (claim : H ⊕ E → Prop) (h : H) :
    WarrantsAt view claim (.inl h) ↔
      WarrantsAt (view ∘ Sum.inl) (claim ∘ Sum.inl) h ∧
      ∀ e, view (.inr e) = view (.inl h) → claim (.inr e) := by
  constructor
  · intro w
    exact ⟨warrantsAt_pullback Sum.inl w,
      fun e same => (warrantsAt_iff _ _ _).mp w (.inr e) same⟩
  · rintro ⟨old, added⟩
    apply (warrantsAt_iff _ _ _).mpr
    intro k same
    cases k with
    | inl k => exact (warrantsAt_iff _ _ _).mp old k same
    | inr e => exact added e same

/-- Identification is needed only at the current view. -/
theorem warrantsAt_iff_of_identifies (view : H → V) (claim : H → Prop) (h : H)
    (identifies : ∀ k, view k = view h → k = h) :
    WarrantsAt view claim h ↔ claim h := by
  constructor
  · exact fun w => (warrantsAt_iff _ _ _).mp w h rfl
  · intro holds
    exact (warrantsAt_iff _ _ _).mpr (fun k same => (identifies k same).symm ▸ holds)

theorem warrantsAt_constant_iff (v : V) (claim : H → Prop) (h : H) :
    WarrantsAt (fun _ => v) claim h ↔ ∀ k, claim k := by
  constructor
  · exact fun w k => (warrantsAt_iff _ _ _).mp w k rfl
  · exact fun all => (warrantsAt_iff _ _ _).mpr (fun k _ => all k)

end OmegaCodex.Cosmos.EncounterPerformance

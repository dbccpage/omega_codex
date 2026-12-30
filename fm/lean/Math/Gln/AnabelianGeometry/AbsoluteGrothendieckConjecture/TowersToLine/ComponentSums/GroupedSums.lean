import Mathlib

namespace AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
noncomputable section

section
variable {α K β : Type} [Field K] [AddCommGroup β] {n : ℕ}

def onSameLine (pt : α → Fin n → K) (x x' : α) : Prop := ∃ c : K, c ≠ 0 ∧ pt x' = c • pt x

theorem onSameLine_refl (pt : α → Fin n → K) (x : α) : onSameLine pt x x := ⟨1, one_ne_zero, (one_smul K _).symm⟩

theorem onSameLine_symm {pt : α → Fin n → K} {x x' : α} (h : onSameLine pt x x') : onSameLine pt x' x := by
  obtain ⟨c, hc, e⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

theorem onSameLine_trans {pt : α → Fin n → K} {x x' x'' : α} (h : onSameLine pt x x') (h' : onSameLine pt x' x'') :
    onSameLine pt x x'' := by
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨c', hc', e'⟩ := h'
  exact ⟨c' * c, mul_ne_zero hc' hc, by rw [e', e, smul_smul]⟩

def sameLineSetoid (pt : α → Fin n → K) : Setoid α :=
  ⟨onSameLine pt, ⟨onSameLine_refl pt, onSameLine_symm, onSameLine_trans⟩⟩

variable (Sp : (Fin n → K) → (Fin n → K) → Prop)

def mutualRelation (pt : α → Fin n → K) (x x' : α) : Prop := Sp (pt x) (pt x') ∧ Sp (pt x') (pt x)

def mutualRelationSetoid (hr : ∀ y, Sp y y) (ht : ∀ y y' y'', Sp y y' → Sp y' y'' → Sp y y'') (pt : α → Fin n → K) : Setoid α :=
  ⟨mutualRelation Sp pt, ⟨fun x => ⟨hr _, hr _⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨ht _ _ _ h.1 h'.1, ht _ _ _ h'.2 h.2⟩⟩⟩

open Classical in
theorem sum_eq_zero_of_class_sums_eq_zero (hr : ∀ y, Sp y y) (ht : ∀ y y' y'', Sp y y' → Sp y' y'' → Sp y y'')
    (hs : ∀ (y y' : Fin n → K) (c : K), c ≠ 0 → (Sp y (c • y') ↔ Sp y y') ∧ (Sp (c • y) y' ↔ Sp y y'))
    (pt : α → Fin n → K) (val : α → β) (XX : Finset α)
    (H : ∀ x0 ∈ XX, ∑ x ∈ XX.filter (onSameLine pt x0), val x ≠ 0 → ∑ x ∈ XX.filter (fun x => mutualRelation Sp pt x x0), val x = 0) :
    ∑ x ∈ XX, val x = 0 := by
  classical
  have hFE : ∀ x x', onSameLine pt x x' → mutualRelation Sp pt x x' := by
    rintro x x' ⟨c, hc, e⟩
    rw [mutualRelation, e, (hs _ _ c hc).1, (hs _ _ c hc).2]
    exact ⟨hr _, hr _⟩
  have hsy : ∀ x x', mutualRelation Sp pt x x' → mutualRelation Sp pt x' x := fun x x' h => ⟨h.2, h.1⟩
  have htr : ∀ x x' x'', mutualRelation Sp pt x x' → mutualRelation Sp pt x' x'' → mutualRelation Sp pt x x'' := fun x x' x'' h h' =>
    ⟨ht _ _ _ h.1 h'.1, ht _ _ _ h'.2 h.2⟩
  refine Finset.sum_cancels_of_partition_cancels (mutualRelationSetoid Sp hr ht pt) ?_
  intro x0 hx0
  by_cases hex : ∃ x1 ∈ XX, mutualRelation Sp pt x1 x0 ∧ ∑ x ∈ XX.filter (onSameLine pt x1), val x ≠ 0
  · obtain ⟨x1, hx1, he, hne⟩ := hex
    rw [← H x1 hx1 hne]
    refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
    exact ⟨fun h => htr _ _ _ h (hsy _ _ he), fun h => htr _ _ _ h he⟩
  · push_neg at hex
    refine Finset.sum_cancels_of_partition_cancels (sameLineSetoid pt) ?_
    intro a ha
    obtain ⟨haX, haE⟩ := Finset.mem_filter.mp ha
    rw [← hex a haX haE]
    refine Finset.sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hb, -⟩, hba⟩
      exact ⟨hb, onSameLine_symm hba⟩
    · rintro ⟨hb, hab⟩
      exact ⟨⟨hb, htr _ _ _ (hsy _ _ (hFE _ _ hab)) haE⟩, onSameLine_symm hab⟩
end
end
end AbsoluteGrothendieck.TowerFormsPoints.ComponentSums

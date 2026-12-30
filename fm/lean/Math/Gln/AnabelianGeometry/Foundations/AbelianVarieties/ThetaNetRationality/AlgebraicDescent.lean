import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section
open Classical
namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem isAlgebraic_of_intermediateField_le₃ {L M : IntermediateField K Ω} (h : L ≤ M) {a : Ω} (ha : IsAlgebraic L a) :
    IsAlgebraic M a := by
  obtain ⟨q, hq, hqa⟩ := ha
  refine ⟨q.map (IntermediateField.inclusion h).toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (IntermediateField.inclusion h).toRingHom.injective).mpr hq
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.aeval_def] at hqa
    exact hqa

theorem FL_monotone (C : Cv K Ω) {L M : IntermediateField K Ω} (h : L ≤ M) :
    C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver M :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem pointField_mono₃ (C : Cv K Ω) {L M : IntermediateField K Ω} (h : L ≤ M) (V : C.CurvePlace₂) :
    C.ptF L V ≤ C.ptF M V := by
  unfold Cv.ptF
  apply IntermediateField.adjoin.mono
  apply Set.union_subset_union h
  rintro a ⟨f, hf, hV, rfl⟩
  exact ⟨f, FL_monotone C h hf, hV, rfl⟩

theorem le_pointField₅ (C : Cv K Ω) (L : IntermediateField K Ω) (V : C.CurvePlace₂) : L ≤ C.ptF L V := by
  intro x hx
  exact IntermediateField.subset_adjoin K _ (Or.inl hx)

theorem mem_of_isAlgebraic_of_mem_sup_generic_pointField (hGv : GenericValuesStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC0 : C.IsCurveModel) (L L' : IntermediateField K Ω)
    (P : Fin C.g → C.CurvePlace₂) (hLL' : L ≤ L') (hgen : C.IsIndependentGenericPoints L' P) (a : Ω) (halg : IsAlgebraic L a)
    (ha : a ∈ L ⊔ ⨆ j, C.ptF ⊥ (P j)) : a ∈ L := by
  let M : ℕ → IntermediateField K Ω := fun m => L ⊔ ⨆ (j : Fin C.g) (_ : (j : ℕ) < m), C.ptF ⊥ (P j)
  have hLM : ∀ m, L ≤ M m := fun m => le_sup_left
  have key : ∀ m, m ≤ C.g → a ∈ M m → a ∈ L := by
    intro m
    induction m with
    | zero =>
      intro _ h
      have : M 0 = L := by
        apply le_antisymm _ (hLM 0)
        apply sup_le le_rfl
        apply iSup_le; intro j; apply iSup_le; intro hj; exact absurd hj (Nat.not_lt_zero _)
      rw [this] at h; exact h
    | succ m ih =>
      intro hm h
      apply ih (Nat.le_of_succ_le hm)
      let j₀ : Fin C.g := ⟨m, hm⟩
      have hsub : M (m + 1) ≤ C.ptF (M m) (P j₀) := by
        apply sup_le ((hLM m).trans (le_pointField₅ C _ _))
        apply iSup_le; intro j; apply iSup_le; intro hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · refine le_trans ?_ (le_pointField₅ C _ _)
          exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
        · have : j = j₀ := Fin.ext hj
          rw [this]; exact pointField_mono₃ C bot_le _
      have hMle : M m ≤ L' ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j₀), C.ptF L' (P i) := by
        apply sup_le (hLL'.trans le_sup_left)
        apply iSup_le; intro j; apply iSup_le; intro hj
        have hne : j ≠ j₀ := fun e => by rw [e] at hj; exact lt_irrefl _ hj
        exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le hne (pointField_mono₃ C bot_le _)))
      have hG := hGv p K k Ω hp hU C hC0
      have hgp : C.IsGenericPointOver (M m) (P j₀) := by
        rw [((hG (M m)).2 (P j₀)).1]
        intro f hf
        exact (((hG _).2 (P j₀)).1.mp (hgen j₀)) f (FL_monotone C hMle hf)
      exact ((((hG (M m)).2 (P j₀)).2.1 hgp a (hsub h)).2) (isAlgebraic_of_intermediateField_le₃ (hLM m) halg)
  have hle : L ⊔ ⨆ j, C.ptF ⊥ (P j) ≤ M C.g :=
    sup_le le_sup_left (iSup_le fun j =>
      le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le j.2 le_rfl)))
  exact key C.g le_rfl (hle ha)

end PadicSections.G.ThetaVarieties

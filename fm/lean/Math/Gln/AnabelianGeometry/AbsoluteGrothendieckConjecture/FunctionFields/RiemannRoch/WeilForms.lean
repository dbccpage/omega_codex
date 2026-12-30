import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch.ResidueForms

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

open Classical in
def singlePlaceAdele (V : Place k F) (a : F) : AA k F :=
  ⟨fun W => if W = V then a else 0, by
    show {W : Place k F | (if W = V then a else 0) ∉ W.1}.Finite
    refine (Set.finite_singleton V).subset fun W hW => ?_
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    simp only [Set.mem_setOf_eq, if_neg h] at hW
    exact hW (zero_mem _)⟩

theorem residueForm_singlePlaceAdele (V : Place k F) (a f : F) : rrW f (singlePlaceAdele V a) = placeResidue V (a * f) := by
  classical
  rw [residueForm_apply, finsum_eq_single _ V]
  · show placeResidue V ((if V = V then a else 0) * f) = _
    rw [if_pos rfl]
  · intro W hW
    show placeResidue W ((if W = V then a else 0) * f) = 0
    rw [if_neg hW, zero_mul]
    exact resF_zero W

theorem resF_uniformizer_zpow_mul_ne_zero (V : Place k F) {f : F} (hf : f ≠ 0) {t : F} (ht : IsUnif V t) :
    placeResidue V (t ^ (-formOrder₂ V f - 1) * f) ≠ 0 := by
  have ht0 := ht.1
  have hdt := dx_ne_zero_of_uniformiser V ht
  set m := formOrder₂ V f with hm
  set g := t ^ (-m) * (f / dx k F t) with hg
  have hg0 : g ≠ 0 := mul_ne_zero (zpow_ne_zero _ ht0) (div_ne_zero hf hdt)
  have hog : ord V g = 0 := by
    rw [hg, ord_mul V (zpow_ne_zero _ ht0) (div_ne_zero hf hdt), ord_zpow, ord_unif V ht, ← ordw_eq_ord_div_dx_uniformizer V ht]
    omega
  have e : t ^ (-m - 1) * f = g * dx k F t / t := by
    rw [hg, zpow_sub_one₀ ht0]
    field_simp
  have hgm : g ∈ V.1 := (mem_iff_ord V g).mpr hog.ge
  obtain ⟨c, hc⟩ := exists_value_thm V hgm
  rw [e, resF_mul_dlog_uniformiser V ht hc]
  rintro rfl
  rw [map_zero, sub_zero, val_lt_one_iff] at hc
  rcases hc with hc | hc
  · exact hg0 hc
  · omega

theorem mem_WW_of_residueForm_mem_OmD (D : Dv k F) {f : F} (h : rrW f ∈ WeilFormsOfDivisor D) : f ∈ WW D := by
  by_cases hf : f = 0
  · exact Or.inl hf
  right
  intro V
  by_contra hlt
  push_neg at hlt
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  apply resF_uniformizer_zpow_mul_ne_zero V hf ht
  rw [← residueForm_singlePlaceAdele]
  apply h.1
  intro W
  classical
  by_cases hW : W = V
  · subst hW
    right
    show -D W ≤ ord W (if W = W then t ^ (-formOrder₂ W f - 1) else 0)
    rw [if_pos rfl, ord_zpow, ord_unif W ht]
    omega
  · left
    show (if W = V then t ^ (-formOrder₂ V f - 1) else 0) = 0
    rw [if_neg hW]

theorem residueForm_mem_weilFormsOfDivisor_iff (D : Dv k F) (f : F) : rrW f ∈ WeilFormsOfDivisor D ↔ f ∈ WW D :=
  ⟨mem_WW_of_residueForm_mem_OmD D, residueForm_mem_weilFormsOfDivisor D⟩

theorem residueFormLinearMap_inj : Function.Injective (residueFormLinearMap : F →ₗ[k] (AA k F →ₗ[k] k)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  by_contra h0
  obtain ⟨V⟩ := exists_place (k := k) (F := F)
  have h1 : rrW f ∈ WeilFormsOfDivisor (Finsupp.single V (formOrder₂ V f + 1)) := by
    have : rrW f = 0 := hf
    rw [this]; exact zero_mem _
  rcases mem_WW_of_residueForm_mem_OmD _ h1 with h2 | h2
  · exact h0 h2
  · have := h2 V
    rw [Finsupp.single_eq_same] at this
    omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

section
variable {k' : Type} [Field k'] [IsAlgClosed k'] {F' : Type} [Field F'] [Algebra (RatFunc k') F']
  [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

theorem ps_mem_iff {a : F →+* F'} {W : Place k' F'} {V : Place k F} (h : W.1.comap a = V.1) (y : F) :
    a y ∈ W.1 ↔ y ∈ V.1 := by
  rw [← h]; exact ValuationSubring.mem_comap.symm

theorem ps_e_pos {a : F →+* F'} {W : Place k' F'} {V : Place k F} (h : W.1.comap a = V.1) {t : F}
    (ht : IsUnif V t) : 1 ≤ ord W (a t) := by
  have h2 : ¬ 0 ≤ ord W (a t)⁻¹ := by
    rw [← map_inv₀, ← mem_iff_ord, ps_mem_iff h, mem_iff_ord, ord_inv, ord_unif V ht]; norm_num
  rw [ord_inv] at h2
  omega

theorem ps_ord {a : F →+* F'} {W : Place k' F'} {V : Place k F} (h : W.1.comap a = V.1) {t : F}
    (ht : IsUnif V t) (f : F) : ord W (a f) = ord W (a t) * ord V f := by
  by_cases hf : f = 0
  · subst hf; simp [ord_zero]
  have ht0 : t ≠ 0 := ht.1
  set n := ord V f
  have htn : t ^ n ≠ 0 := zpow_ne_zero _ ht0
  set u := f / t ^ n with hu
  have hu0 : u ≠ 0 := div_ne_zero hf htn
  have hou : ord V u = 0 := by
    rw [hu, ord_div V hf htn, ord_zpow, ord_unif V ht]; ring
  have hm1 : a u ∈ W.1 := (ps_mem_iff h _).2 (by rw [mem_iff_ord, hou])
  have hm2 : a u⁻¹ ∈ W.1 := (ps_mem_iff h _).2 (by rw [mem_iff_ord, ord_inv, hou]; norm_num)
  rw [mem_iff_ord] at hm1 hm2
  rw [map_inv₀, ord_inv] at hm2
  have hou' : ord W (a u) = 0 := by omega
  have hfu : f = u * t ^ n := by rw [hu, div_mul_cancel₀ _ htn]
  have hu0' : a u ≠ 0 := (_root_.map_ne_zero _).mpr hu0
  have htn' : a (t ^ n) ≠ 0 := (_root_.map_ne_zero _).mpr htn
  rw [hfu, map_mul, ord_mul W hu0' htn', hou', map_zpow₀, ord_zpow]
  ring

theorem ps_ord_iso {σ : F ≃+* F'} {W : Place k' F'} {V : Place k F} (h : W.1.comap σ.toRingHom = V.1) (f : F) :
    ord W (σ f) = ord V f := by
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm V
  obtain ⟨s, -, hs⟩ := exists_ord_eq W 1
  have h1 := ps_e_pos h ht
  have h2 := ps_ord h ht (σ.symm s)
  have h3 := ps_ord h ht f
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at h1 h2 h3
  rw [hs] at h2
  have h4 : ord W (σ t) = 1 := Int.eq_one_of_mul_eq_one_right (by omega) h2.symm
  rw [h3, h4, one_mul]

def ps_cm (σ : F ≃+* F') (h : ∀ c : k, ∃ d : k', σ (algebraMap k F c) = algebraMap k' F' d) (W : Place k' F') :
    Place k F :=
  ⟨W.1.comap σ.toRingHom, fun c => by
    obtain ⟨d, hd⟩ := h c
    change σ _ ∈ W.1
    rw [hd]; exact W.2.1 d, fun e => W.2.2 (eq_top_iff.2 fun y _ => by
      have : σ.symm y ∈ W.1.comap σ.toRingHom := e ▸ ValuationSubring.mem_top _
      have h2 : σ (σ.symm y) ∈ W.1 := this
      rwa [RingEquiv.apply_symm_apply] at h2)⟩

theorem ps_cm_mem (σ : F ≃+* F') (h : ∀ c : k, ∃ d : k', σ (algebraMap k F c) = algebraMap k' F' d)
    (W : Place k' F') (y : F) : y ∈ (ps_cm σ h W).1 ↔ σ y ∈ W.1 := Iff.rfl
end

theorem ps_eq_of_le {V V' : Place k F} (h : ∀ y : F, y ∈ V.1 → y ∈ V'.1) : V = V' := by
  refine Subtype.ext (le_antisymm h fun y hy => ?_)
  by_contra hn
  refine V'.2.2 (eq_top_iff.2 fun z _ => ?_)
  rw [mem_iff_ord] at hn
  have hy0 : y ≠ 0 := by rintro rfl; rw [ord_zero] at hn; omega
  by_cases hz : z = 0
  · rw [hz]; exact V'.1.zero_mem
  have hp : y ^ (ord V z).natAbs ≠ 0 := pow_ne_zero _ hy0
  have h1 : z / y ^ (ord V z).natAbs ∈ V.1 := by
    rw [mem_iff_ord, ord_div V hz hp, ord_pow]
    have := Int.natCast_natAbs (ord V z)
    have h3 := neg_abs_le (ord V z)
    have h4 := abs_nonneg (ord V z)
    rw [this]; nlinarith
  rw [← div_mul_cancel₀ z hp]
  exact V'.1.mul_mem _ _ (h _ h1) (pow_mem hy _)

section
variable {F' : Type} [Field F'] [Algebra F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

include k in
theorem ps_findim : FiniteDimensional F F' := by
  set x : F := algebraMap (RatFunc k) F RatFunc.X
  have htr : Transcendental k x := trans_X
  have htr' : Transcendental k (algebraMap F F' x) := fun halg => htr
    ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom k F F') (algebraMap F F').injective).mp halg)
  have h1 := finiteDimensional_adjoin_of_transcendental₅ htr'
  have heq : k⟮algebraMap F F' x⟯ = k⟮x⟯.map (IsScalarTower.toAlgHom k F F') := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [heq] at h1
  have h2 : Module.Finite k⟮x⟯ F' := Module.Finite.of_equiv_equiv
    (IntermediateField.equivMap k⟮x⟯ (IsScalarTower.toAlgHom k F F')).symm.toRingEquiv (RingEquiv.refl F') (by
      ext y
      obtain ⟨z, rfl⟩ := (IntermediateField.equivMap k⟮x⟯ (IsScalarTower.toAlgHom k F F')).surjective y
      simp; rfl)
  exact Module.Finite.of_restrictScalars_finite k⟮x⟯ F F'

theorem ps_mem_int {W : Place k F'} (hF : ∀ a : F, algebraMap F F' a ∈ W.1) (y : F') : y ∈ W.1 := by
  have := ps_findim (k := k) (F := F) (F' := F')
  set v := W.1.valuation
  have hy : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  set p := (minpoly F y).map (algebraMap F F')
  have hlift : p ∈ lifts (algebraMap v.valuationSubring F') := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have hm : p.coeff n ∈ v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff, ValuationSubring.valuation_le_one_iff]
      rw [coeff_map]; exact hF _
    exact ⟨⟨_, hm⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift ((minpoly.monic hy).map _)
  have hint : IsIntegral v.valuationSubring y := by
    refine ⟨q, hqm, ?_⟩
    rw [eval₂_eq_eval_map, hq, eval_map_algebraMap, minpoly.aeval]
  have h1 := (Valuation.valuationSubring.integers v).mem_of_integral hint
  rw [Valuation.mem_integer_iff, ValuationSubring.valuation_le_one_iff] at h1
  exact h1

variable (F) in
def placeBelowExtension (W : Place k F') : Place k F :=
  ⟨W.1.comap (algebraMap F F'), fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact W.2.1 c,
    fun h => W.2.2 (by
      rw [eq_top_iff]
      intro y _
      exact ps_mem_int (F := F) (fun a => by
        have : a ∈ W.1.comap (algebraMap F F') := h ▸ ValuationSubring.mem_top a
        exact ValuationSubring.mem_comap.mp this) y)⟩

theorem comap_eq_placeBelowExtension (W : Place k F') : W.1.comap (algebraMap F F') = (placeBelowExtension F W).1 := rfl

theorem ps_over_iff {W : Place k F'} {V : Place k F} : W.1.comap (algebraMap F F') = V.1 ↔ placeBelowExtension F W = V :=
  ⟨fun h => Subtype.ext h, fun h => by rw [← h]; rfl⟩
end

end
end AbsoluteGrothendieck.CurvePicardCorrespondences

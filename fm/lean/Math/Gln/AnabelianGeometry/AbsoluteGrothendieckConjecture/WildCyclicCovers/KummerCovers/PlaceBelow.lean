import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.WildCyclicCovers.Cy
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {F' : Type} [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

theorem mem_place_of_forall_algebraMap_mem₂ {V' : Place k F'} (hF : ∀ a : F, algebraMap F F' a ∈ V'.1) (y : F') : y ∈ V'.1 := by
  set v := V'.1.valuation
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

def restrictedPlace (V' : Place k F') : Place k F :=
  ⟨V'.1.comap (algebraMap F F'), fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact V'.2.1 c,
    fun h => V'.2.2 (by
      rw [eq_top_iff]
      intro y _
      exact mem_place_of_forall_algebraMap_mem₂ (fun a => by
        have : a ∈ V'.1.comap (algebraMap F F') := h ▸ ValuationSubring.mem_top a
        exact ValuationSubring.mem_comap.mp this) y)⟩

theorem comap_eq_restrictedPlace (V' : Place k F') : V'.1.comap (algebraMap F F') = (restrictedPlace (F := F) V').1 := rfl

theorem comap_eq_iff_restrictedPlace_eq {V' : Place k F'} {V : Place k F} : V'.1.comap (algebraMap F F') = V.1 ↔ restrictedPlace V' = V := by
  constructor
  · intro h; exact Subtype.ext h
  · intro h; rw [← h]; rfl

theorem algebraMap_mem_place_of_comap_eq₂ {V' : Place k F'} {V : Place k F} (h : V'.1.comap (algebraMap F F') = V.1) {a : F}
    (ha : a ∈ V.1) : algebraMap F F' a ∈ V'.1 := by
  rw [← h] at ha; exact ValuationSubring.mem_comap.mp ha

theorem algebraMap_mem_place_iff_of_comap_eq₂ {V' : Place k F'} {V : Place k F} (h : V'.1.comap (algebraMap F F') = V.1) (a : F) :
    algebraMap F F' a ∈ V'.1 ↔ a ∈ V.1 := by
  rw [← h]; exact ValuationSubring.mem_comap.symm

theorem one_le_ord_algebraMap_of_isUnif {V' : Place k F'} {V : Place k F} (h : V'.1.comap (algebraMap F F') = V.1) {t : F}
    (ht : IsUnif V t) : 1 ≤ ord V' (algebraMap F F' t) := by
  have h1 : 0 ≤ ord V' (algebraMap F F' t) := by
    rw [← mem_iff_ord, algebraMap_mem_place_iff_of_comap_eq₂ h, mem_iff_ord, ord_unif V ht]; norm_num
  have h2 : ¬ 0 ≤ ord V' (algebraMap F F' t)⁻¹ := by
    rw [← map_inv₀, ← mem_iff_ord, algebraMap_mem_place_iff_of_comap_eq₂ h, mem_iff_ord, ord_inv, ord_unif V ht]; norm_num
  rw [ord_inv] at h2
  omega

theorem ord_aux {V' : Place k F'} {V : Place k F} (h : V'.1.comap (algebraMap F F') = V.1) {t : F}
    (ht : IsUnif V t) (f : F) : ord V' (algebraMap F F' f) = ord V' (algebraMap F F' t) * ord V f := by
  by_cases hf : f = 0
  · subst hf; simp [ord_zero]
  have ht0 : t ≠ 0 := ht.1
  set n := ord V f
  have htn : t ^ n ≠ 0 := zpow_ne_zero _ ht0
  set u := f / t ^ n with hu
  have hu0 : u ≠ 0 := div_ne_zero hf htn
  have hou : ord V u = 0 := by
    rw [hu, ord_div V hf htn, ord_zpow, ord_unif V ht]; ring
  have hm1 : algebraMap F F' u ∈ V'.1 := algebraMap_mem_place_of_comap_eq₂ h (by rw [mem_iff_ord, hou])
  have hm2 : algebraMap F F' u⁻¹ ∈ V'.1 := algebraMap_mem_place_of_comap_eq₂ h (by rw [mem_iff_ord, ord_inv, hou]; norm_num)
  rw [mem_iff_ord] at hm1 hm2
  rw [map_inv₀, ord_inv] at hm2
  have hou' : ord V' (algebraMap F F' u) = 0 := by omega
  have hfu : f = u * t ^ n := by rw [hu, div_mul_cancel₀ _ htn]
  have hu0' : algebraMap F F' u ≠ 0 := (_root_.map_ne_zero _).mpr hu0
  have htn' : algebraMap F F' (t ^ n) ≠ 0 := (_root_.map_ne_zero _).mpr htn
  rw [hfu, map_mul, ord_mul V' hu0' htn', hou', map_zpow₀, ord_zpow]
  ring

end
end AbsoluteGrothendieck.WildCyclicCovers.Cy

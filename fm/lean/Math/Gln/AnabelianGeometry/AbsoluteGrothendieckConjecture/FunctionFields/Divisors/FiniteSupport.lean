import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem finite_setOf_poles₂ (z : F) : {V : Place k F | z ∉ V.1}.Finite := by
  classical
  let T := (UniqueFactorizationMonoid.normalizedFactors (thmDen k z)).toFinset
  have hT : ∀ p ∈ T, p.Monic ∧ Irreducible p := fun p hp => by
    have hp' := Multiset.mem_toFinset.mp hp
    exact ⟨p1_monic_of_mem hp', UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp'⟩
  refine ((finite_liesOverInfty_thm (k := k) (F := F)).union
    (Set.Finite.biUnion T.finite_toSet fun p hp =>
      finite_liesOver_thm (F := F) (hT p hp).1 (hT p hp).2)).subset ?_
  intro V hV
  by_cases hinf : LiesOverInfty V
  · exact Or.inl hinf
  · right
    obtain ⟨p, hp, hirr, hVp⟩ := places_exists_lt V hinf
    have hd : p ∣ thmDen k z := by
      by_contra hd
      exact hV (thm_mem_of_not_dvd hp hirr z hd V hVp)
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      (thm_mem_normalizedFactors hp hirr (thmDen_ne_zero z) hd))) hVp

theorem finite_support_ord₂ (f : F) : (Function.support fun V : Place k F => ord V f).Finite := by
  by_cases hf : f = 0
  · convert Set.finite_empty
    ext V
    simp [hf, ord_zero]
  refine ((finite_setOf_poles₂ f).union (finite_setOf_poles₂ f⁻¹)).subset ?_
  intro V hV
  have hV' : ord V f ≠ 0 := hV
  rcases lt_or_gt_of_ne hV' with h | h
  · left
    intro hm
    exact absurd ((mem_iff_ord V f).mp hm) (not_le.mpr h)
  · right
    intro hm
    have := (mem_iff_ord V f⁻¹).mp hm
    rw [ord_inv] at this
    omega

theorem dx_algebraMap_ratFunc_X : dx k F (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
  have h := (extendsRatFuncDeriv_dx (k := k) (F := F)) RatFunc.X
  rw [h, ← RatFunc.algebraMap_X, ratDeriv_algebraMap_thm, Polynomial.derivative_X, map_one, map_one]

theorem ordw_one_nonneg_of_not_liesOverInfty (V : Place k F) (hV : ¬ LiesOverInfty V) : 0 ≤ formOrder₂ V (1 : F) := by
  have hx : algebraMap (RatFunc k) F RatFunc.X ∈ V.1 := by
    have := mem_of_not_liesOverInfty V hV Polynomial.X
    rwa [RatFunc.algebraMap_X] at this
  have := ordw_dx_nonneg_of_mem V hx
  rwa [dx_algebraMap_ratFunc_X] at this

theorem ordw_one_nonpos_of_integral_bases (V : Place k F) {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) {ι : Type} [Fintype ι] (b bd : ι → F)
    (hrep : ∀ y : F, y = ∑ i, Algebra.trace (RatFunc k) F (y * b i) • bd i)
    (hgood : ∀ W : Place k F, LiesOver W p → ∀ i, b i ∈ W.1 ∧ bd i ∈ W.1 ∧ dx k F (bd i) ∈ W.1) :
    formOrder₂ V (1 : F) ≤ 0 := by
  obtain ⟨t, ht, hW⟩ := uniff_exists V
  have htW : ∀ W : Place k F, LiesOver W p → t ∈ W.1 := by
    intro W hWp
    by_cases hWV : W = V
    · subst hWV
      exact (W.1.valuation_le_one_iff t).mp ht.2.1.le
    · exact (W.1.valuation_le_one_iff t).mp (hW W (comap_eq_of_liesOver hp hirr hWp hV) hWV).le
  have hc : ∀ i, ¬ p ∣ (Algebra.trace (RatFunc k) F (t * b i)).denom := fun i =>
    (cutFin_mem_iff hirr.prime _).mp (char_trace_mem (A := cutFin p hirr.prime)
      (char_intAt_fin_of hp hirr fun W hWp => mul_mem (htW W hWp) (hgood W hWp i).1))
  have hD : ∀ g : RatFunc k, dx k F (algebraMap (RatFunc k) F g) =
      algebraMap (RatFunc k) F (ratDeriv g) := extendsRatFuncDeriv_dx
  have key : dx k F (∑ i, Algebra.trace (RatFunc k) F (t * b i) • bd i) ∈ V.1 := by
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (mem_of_liesOver hp hirr hV (hc i)) (hgood V hV i).2.2)
      (mul_mem (hgood V hV i).2.1 (mem_of_liesOver hp hirr hV (char_ratDeriv_denom hirr.prime (hc i))))
  rw [← hrep t] at key
  have h1 : ord V t ≠ 0 := by rw [ord_unif V ht]; norm_num
  obtain ⟨hne, hwt⟩ := ordw_dx_eq_ord_sub_one V h1
  rw [ordw_eq_ord_add_ordw_one V hne, ord_unif V ht] at hwt
  have h0 := (mem_iff_ord V _).mp key
  linarith

theorem finite_support_ordw_one : (Function.support fun V : Place k F => formOrder₂ V (1 : F)).Finite := by
  classical
  let b := Module.finBasis (RatFunc k) F
  let B := Algebra.traceForm (RatFunc k) F
  have hB : B.Nondegenerate := traceForm_nondegenerate (RatFunc k) F
  let bd := B.dualBasis hB b
  have hrep : ∀ y : F, y = ∑ i, Algebra.trace (RatFunc k) F (y * b i) • bd i := by
    intro y
    conv_lhs => rw [← bd.sum_repr y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
  let Bad : Set (Place k F) := ⋃ i, ({W | b i ∉ W.1} ∪ {W | bd i ∉ W.1} ∪ {W | dx k F (bd i) ∉ W.1})
  have hBad : Bad.Finite := Set.finite_iUnion fun i =>
    ((finite_setOf_poles₂ _).union (finite_setOf_poles₂ _)).union (finite_setOf_poles₂ _)
  refine ((finite_liesOverInfty_thm (k := k) (F := F)).union (hBad.biUnion fun W _ =>
    cutex_finite_comap W)).subset ?_
  intro V hV
  have hV' : formOrder₂ V (1 : F) ≠ 0 := hV
  by_cases hinf : LiesOverInfty V
  · exact Or.inl hinf
  right
  by_contra hno
  obtain ⟨p, hp, hirr, hVp⟩ := places_exists_lt V hinf
  have hgood : ∀ W : Place k F, LiesOver W p → ∀ i, b i ∈ W.1 ∧ bd i ∈ W.1 ∧ dx k F (bd i) ∈ W.1 := by
    intro W hW i
    by_contra hc
    apply hno
    refine Set.mem_biUnion (x := W) ?_ (comap_eq_of_liesOver hp hirr hVp hW)
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simp only [Set.mem_union, Set.mem_setOf_eq]
    tauto
  have := ordw_one_nonpos_of_integral_bases V hp hirr hVp b bd hrep hgood
  have := ordw_one_nonneg_of_not_liesOverInfty V hinf
  omega

theorem ordw_support_finite (f : F) : (Function.support fun V : Place k F => formOrder₂ V f).Finite := by
  by_cases hf : f = 0
  · convert Set.finite_empty
    ext V
    simp [hf, ordw_zero_eq_zero]
  refine ((finite_support_ord₂ f).union finite_support_ordw_one).subset ?_
  intro V hV
  have hV' : formOrder₂ V f ≠ 0 := hV
  rw [ordw_eq_ord_add_ordw_one V hf] at hV'
  by_contra h
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
  omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

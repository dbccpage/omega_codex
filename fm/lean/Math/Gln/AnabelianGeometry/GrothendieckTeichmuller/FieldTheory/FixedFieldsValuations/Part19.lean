import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem algebraMap_polynomial_mem_of_geo {V : ValuationSubring RatFuncClosure₂} (hG : Geo V) (ht : tt ∈ V) (a : ℚ[X]) :
    algebraMap ℚ[X] RatFuncClosure₂ a ∈ V := by
  rw [algebraMap_ratFuncClosure_eq_aeval, aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hG (algebraMap ℚ Qb (a.coeff i))) (pow_mem ht _)

theorem valuationLemmaFourth_holds : ValuationLemmaFourth := fun V hG ht w hw => by
  have : IsIntegral V w := IsIntegral.map_of_comp_eq ((algebraMap ℚ[X] RatFuncClosure₂).codRestrict V (algebraMap_polynomial_mem_of_geo hG ht))
    (RingHom.id RatFuncClosure₂) rfl ((mem_integralOverRatPolynomial_iff w).1 hw)
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact y.2

theorem tt_mem_of_valuation_sub_lt_one {V : ValuationSubring RatFuncClosure₂} {b : Qb} (hG : Geo V) (h : V.valuation (tt - b) < 1) : tt ∈ V := by
  simpa using add_mem (V.mem_of_valuation_le_one _ h.le) (hG b)

theorem residue_eq_iff_valuation_sub_lt_one₇ (V : ValuationSubring RatFuncClosure₂) (x y : V) :
    IsLocalRing.residue V x = IsLocalRing.residue V y ↔ V.valuation (x - y : RatFuncClosure₂) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl

theorem residueFieldAtPointEqAlgClosure_of (v4 : ValuationLemmaFourth) (v5 : ValuationRingUnitDenominator) : ResidueFieldAtPointEqAlgClosure := by
  intro V b hG hb v hv
  have ht := tt_mem_of_valuation_sub_lt_one hG hb
  have : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed
  let κ : Qb →+* V := (algebraMap Qb RatFuncClosure₂).codRestrict V hG
  let ι : ℚ[X] →+* V := (algebraMap ℚ[X] RatFuncClosure₂).codRestrict V (algebraMap_polynomial_mem_of_geo hG ht)
  let ρ := IsLocalRing.residue V
  have e : ρ.comp ι = (ρ.comp κ).comp (aeval b : ℚ[X] →ₐ[ℚ] Qb).toRingHom :=
    Polynomial.ringHom_ext' (Subsingleton.elim _ _) ((residue_eq_iff_valuation_sub_lt_one₇ V _ _).2 (by
      change V.valuation (algebraMap ℚ[X] RatFuncClosure₂ X - (aeval b (X : ℚ[X]) : Qb)) < 1
      rwa [algebraMap_ratFuncClosure_eq_aeval, aeval_X, aeval_X]))
  have key : ∀ w : V, w.1 ∈ IntegralOverRatPolynomial → ∃ c, ρ (κ c) = ρ w := fun w hw => by
    obtain ⟨p, hp, h⟩ := (mem_integralOverRatPolynomial_iff _).1 hw
    have h1 : eval₂ ι w p = 0 := Subtype.ext ((hom_eval₂ p ι V.subtype w).trans h)
    have h2 := congrArg ρ h1
    rw [hom_eval₂, e, ← eval₂_map, map_zero, ← eval_map] at h2
    have h3 := (mem_roots ((hp.map _).map _).ne_zero).2 h2
    rw [(IsAlgClosed.splits _).roots_map] at h3
    obtain ⟨c, -, hc⟩ := Multiset.mem_map.1 h3
    exact ⟨c, hc⟩
  obtain ⟨s, s1, s2, s3⟩ := v5 V hG ht v hv
  obtain ⟨c, hc⟩ := key ⟨s, v4 V hG ht s s1⟩ s1
  obtain ⟨c', hc'⟩ := key (⟨s, v4 V hG ht s s1⟩ * ⟨v, hv⟩) s3
  have n : ρ ⟨s, v4 V hG ht s s1⟩ ≠ 0 := fun k => by
    have := (residue_eq_iff_valuation_sub_lt_one₇ V _ 0).1 (k.trans (map_zero _).symm)
    simp [s2] at this
  refine ⟨c' / c, (residue_eq_iff_valuation_sub_lt_one₇ V ⟨v, hv⟩ (κ (c' / c))).1 ?_⟩
  change ρ _ = (ρ.comp κ) _
  rw [map_div₀, RingHom.comp_apply, RingHom.comp_apply, hc, hc', map_mul, mul_div_cancel_left₀ _ n]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem algebraMap_ratFuncClosure_eq_aeval (a : ℚ[X]) : algebraMap ℚ[X] RatFuncClosure₂ a = aeval tt a := by
  have : tt = algebraMap ℚ[X] RatFuncClosure₂ X := by
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) RatFuncClosure₂, RatFunc.algebraMap_X]; rfl
  have h2 : algebraMap ℚ[X] RatFuncClosure₂ = (aeval tt : ℚ[X] →ₐ[ℚ] RatFuncClosure₂).toRingHom :=
    Polynomial.ringHom_ext' (Subsingleton.elim _ _) (by simp [this])
  rw [h2]; rfl

theorem mem_integralOverRatPolynomial_iff (w : RatFuncClosure₂) : w ∈ IntegralOverRatPolynomial ↔ IsIntegral ℚ[X] w := by
  let φ : ℚ[X] →+* Algebra.adjoin ℚ {tt} := (algebraMap ℚ[X] RatFuncClosure₂).codRestrict _ fun a => by
    rw [algebraMap_ratFuncClosure_eq_aeval]; exact aeval_mem_adjoin_singleton ℚ tt
  have hs : Function.Surjective φ := fun ⟨x, hx⟩ => by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    exact ⟨p, Subtype.ext (algebraMap_ratFuncClosure_eq_aeval p)⟩
  refine ⟨fun ⟨p, hp, h⟩ => ?_, fun h => IsIntegral.map_of_comp_eq φ (RingHom.id RatFuncClosure₂) rfl h⟩
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_degree_eq_and_monic (map_surjective φ hs p) hp
  exact ⟨q, hq, by rwa [eval₂_map] at h⟩

theorem fixedFieldValuationFact1_holds : FixedFieldValuationFact1 := fun _ => Iff.rfl
theorem fixedFieldValuationFact2_holds : FixedFieldValuationFact2 := fun c => IsIntegral.tower_top (R := ℚ) (mem_algebraicClosure_iff'.1 c.2)
theorem fixedFieldValuationFact3_holds : FixedFieldValuationFact3 := fun a w h => (mem_integralOverRatPolynomial_iff _).2 (((mem_integralOverRatPolynomial_iff w).1 h).map (a.restrictScalars ℚ[X]))
theorem fixedFieldValuationFact4_holds : FixedFieldValuationFact4 := fun w => by
  obtain ⟨d, hd, h⟩ := ((IsFractionRing.isAlgebraic_iff ℚ[X] (RatFunc ℚ) RatFuncClosure₂).2
    (Algebra.IsAlgebraic.isAlgebraic w)).exists_integral_multiple
  exact ⟨_, (mem_integralOverRatPolynomial_iff _).2 h, d, hd, by rw [Algebra.smul_def, algebraMap_ratFuncClosure_eq_aeval, mul_comm]⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

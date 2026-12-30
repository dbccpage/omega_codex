import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.WeightOneStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.RegularFormKummerElement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.KummerTheory.RootsOfUnitsInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaElements

namespace AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.Un
noncomputable section

theorem exists_place_at_infinity (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] : ∃ O : ValuationSubring Ω, AtI K O := by
  have ht : Transcendental K (LineInertia.tt K Ω)⁻¹ := fun h => LineInertia.transcendental_lineCoordinate K Ω (IsAlgebraic.inv_iff.1 h)
  obtain ⟨V, hV⟩ := AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃.exists_valuationSubring_eval_eq_zero_iff (k := K) (LineInertia.tt K Ω)⁻¹ ht 0
  refine ⟨V, fun c => ?_, fun h => ?_⟩
  · have h := (hV (Polynomial.C c)).1
    rwa [Polynomial.aeval_C] at h
  · have h1 := (hV Polynomial.X).2.1 (by simp)
    rw [Polynomial.aeval_X] at h1
    have h2 := (V.valuation_le_one_iff _).2 h
    have h0 : LineInertia.tt K Ω ≠ 0 := fun e => LineInertia.transcendental_lineCoordinate K Ω (e ▸ isAlgebraic_zero)
    have h3 := mul_lt_one_of_nonneg_of_lt_one_left zero_le' h1 h2
    rw [← map_mul, inv_mul_cancel₀ h0, map_one] at h3
    exact lt_irrefl _ h3

theorem tw_nf : Nf_Cut := by
  intro K _ _ Ω _ _ _ _ _ n y M r a g _ hr ha hg hR hf
  obtain ⟨O, hO⟩ := exists_place_at_infinity K Ω
  let e : Fin n → ℕ := fun c => if a c ≠ 0 then (M : ℕ) - a c else 0
  have r0 : ∀ c : Fin n, r c ≠ 0 := fun c => root_X_sub_algebraic_ne_zero (isAlgebraic_algebraMap (y c)) (hr c)
  have h1 : g * ∏ c : Fin n, r c ^ e c = g / (∏ c : Fin n, r c ^ a c) *
      ∏ c : Fin n, (r c ^ (M : ℕ)) ^ (if a c ≠ 0 then 1 else 0) := by
    rw [div_mul_eq_mul_div, eq_div_iff (Finset.prod_ne_zero_iff.2 fun c _ => pow_ne_zero _ (r0 c)), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← pow_add, ← pow_mul]
    congr 1
    have := ha c
    simp only [e]
    split_ifs <;> omega
  have h2 := lt_sum_exponents_of_geometric_fixed y M e hg hR (R := ∏ c : Fin n, r c ^ e c) (by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun d _ => by rw [← pow_mul, mul_comm, pow_mul, hr d]) (fun γ hγ => by
    rw [h1, map_mul, hf γ hγ, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [hr d, map_pow, map_sub, AlgEquiv.commutes, hγ _ (isAlgebraic_algebraMap (y d))]) hO
  have h3 : ∑ c : Fin n, a c + ∑ c : Fin n, e c =
      (M : ℕ) * (Finset.univ.filter fun c : Fin n => a c ≠ 0).card := by
    rw [← Finset.sum_add_distrib, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := ha c
    simp only [e]
    split_ifs <;> omega
  omega

end
end AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters

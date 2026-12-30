import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.ConstantResidue

universe u

namespace PadicSections
namespace Y

open B Polynomial

variable {K' F : Type u} [Field K'] [Field F] [Algebra K' F]

theorem ne_zero_of_isUnif₁₆ (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) : t ≠ 0 := by
  rintro rfl
  apply Q.2.2
  refine eq_top_iff.2 fun z _ => (Q.1.valuation_le_one_iff z).1 ?_
  by_contra hz
  push Not at hz
  have h1 : Q.1.valuation z⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hz
  have h2 := ht.2 _ h1
  rw [map_zero, le_zero_iff, map_eq_zero, inv_eq_zero] at h2
  rw [h2, map_zero] at hz
  exact absurd hz (not_lt.2 zero_le)

theorem Disc_tr (hF : IsFunField K' F) (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) :
    Transcendental K' t := by
  intro halg
  obtain ⟨c, rfl⟩ := hF.2.2 t halg
  have hc : c ≠ 0 := by
    rintro rfl; exact ne_zero_of_isUnif₁₆ Q ht (map_zero _)
  have := ht.1
  rw [PadicSections.K.PlaceChartPoint.cval Q c hc] at this
  exact lt_irrefl _ this

theorem Disc_poly (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) {q : K'[X]} (hq : q ≠ 0) :
    ∃ k : ℕ, Q.1.valuation (aeval t q) = Q.1.valuation t ^ k := by
  obtain ⟨r, hr, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
  refine ⟨q.rootMultiplicity 0, ?_⟩
  have h0 : r.eval 0 ≠ 0 := by
    intro h
    apply hnd
    rw [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero]
    exact h
  have hlt : Q.1.valuation (t - algebraMap K' F 0) < 1 := by rw [map_zero, sub_zero]; exact ht.1
  have h1 := PadicSections.K.PlaceChartPoint.aeval_sub Q hlt r
  rw [← PadicSections.K.PlaceChartPoint.cval Q _ h0] at h1
  have h2 := Valuation.map_eq_of_sub_lt _ h1
  rw [PadicSections.K.PlaceChartPoint.cval Q _ h0] at h2
  conv_lhs => rw [hr]
  rw [map_mul, map_mul, h2, mul_one, map_pow, map_pow, map_sub, aeval_X, aeval_C, map_zero, sub_zero]

theorem not_forall_valuation_lt_unif_pow (hF : IsFunField K' F) (Q : HPlace K' F) {t : F} (ht : IsUnif Q t)
    {f : F} (hf : f ≠ 0) (H : ∀ m : ℕ, Q.1.valuation f < Q.1.valuation t ^ m) : False := by
  set v := Q.1.valuation with hv
  have hvf : v f ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hA : ∀ m : ℕ, 1 < v f⁻¹ * v t ^ m := by
    intro m
    rw [map_inv₀, mul_comm, ← div_eq_mul_inv, one_lt_div₀ (zero_lt_iff.2 hvf)]
    exact H m
  have ha : 1 < v f⁻¹ := by simpa using hA 0
  obtain ⟨p, hp, he⟩ := isAlgebraic_adjoin_of_transcendental₉ hF (Disc_tr hF Q ht) f⁻¹
  have htle : v t ≤ 1 := ht.1.le
  refine not_root_of_leading_term_dominant Q _ f⁻¹ p hp he ha (fun i => ?_) ?_
  · obtain ⟨q, hq⟩ := Res_coef (p.coeff i)
    rw [hq]
    exact PadicSections.K.PlaceChartPoint.aeval_le Q htle q
  · obtain ⟨q, hq⟩ := Res_coef p.leadingCoeff
    obtain ⟨k, hk⟩ := Disc_poly Q ht (Res_lead hp hq)
    rw [hq, hk, mul_comm]
    exact hA k

end Y
end PadicSections

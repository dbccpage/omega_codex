import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Statement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem key_lift_denominator_ne_zero_and_valuation_le_one {M : Type} [Field M] (v : ValuationSubring M) (q : ℕ)
    (hq : 1 < q) (H : ∀ x ∈ v, v.valuation (x ^ q - x) < 1) (y : M) :
    (1 + (y ^ q - y)) ≠ 0 ∧ v.valuation (y / (1 + (y ^ q - y))) ≤ 1 := by
  by_cases hy : v.valuation y ≤ 1
  · have hyv : y ∈ v := (ValuationSubring.valuation_le_one_iff v y).mp hy
    have h1 : v.valuation (1 + (y ^ q - y)) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left v.valuation (by rw [map_one]; exact H y hyv), map_one]
    have hd : (1 + (y ^ q - y)) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    refine ⟨hd, ?_⟩
    rw [map_div₀, h1, div_one]; exact hy
  · have hy' : 1 < v.valuation y := lt_of_not_ge hy
    have hlt : v.valuation y < v.valuation y ^ q := lt_self_pow₀ hy' hq
    have h2 : v.valuation (y ^ q - y) = v.valuation y ^ q := by
      rw [Valuation.map_sub_eq_of_lt_left v.valuation (by rw [map_pow]; exact hlt), map_pow]
    have h3 : v.valuation (1 + (y ^ q - y)) = v.valuation y ^ q := by
      rw [Valuation.map_add_eq_of_lt_right v.valuation (by rw [map_one, h2]; exact lt_trans hy' hlt), h2]
    have hpos : 0 < v.valuation y ^ q := lt_of_lt_of_le zero_lt_one (le_of_lt (lt_trans hy' hlt))
    have hd : (1 + (y ^ q - y)) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h3; rw [← h3] at hpos; exact lt_irrefl _ hpos
    refine ⟨hd, ?_⟩
    rw [map_div₀, h3, div_le_one₀ hpos]; exact le_of_lt hlt

theorem liftToConjugateIntersection_proof : LiftToConjugateIntersection := by
  intro M G _ _ _ _ p hp _ v m hm H u hu
  have hq : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  refine ⟨u / (1 + (u ^ (p ^ m) - u)), ?_, ?_⟩
  · intro g
    have e : g • (u / (1 + (u ^ (p ^ m) - u))) =
        (g • u) / (1 + ((g • u) ^ (p ^ m) - g • u)) := by
      rw [smul_div₀', smul_add, smul_sub, smul_one, smul_pow']
    rw [e]
    exact (ValuationSubring.valuation_le_one_iff v _).mp
      (key_lift_denominator_ne_zero_and_valuation_le_one v (p ^ m) hq H (g • u)).2
  · obtain ⟨hd, -⟩ := key_lift_denominator_ne_zero_and_valuation_le_one v (p ^ m) hq H u
    have hun : v.valuation (1 + (u ^ (p ^ m) - u)) = 1 :=
      by rw [Valuation.map_add_eq_of_lt_left v.valuation (by rw [map_one]; exact H u hu), map_one]
    have e : u - u / (1 + (u ^ (p ^ m) - u)) =
        u * (u ^ (p ^ m) - u) / (1 + (u ^ (p ^ m) - u)) := by
      field_simp; ring
    rw [e, map_div₀, hun, div_one, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
      ((ValuationSubring.valuation_le_one_iff v u).mpr hu)) (H u hu)

end KummerReductionSourceData
end G
end PadicSections

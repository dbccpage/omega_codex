import Gln.AnabelianGeometry.Foundations.LFunctions.ModEllCongruence.RootValuationStatement

noncomputable section

namespace PadicSections
namespace G
namespace ValuationStatement

open Polynomial

theorem val_holds : RootValuationOfPowerDivisibility := by
  intro p _ Q N s LV LU C hN hC hdvd al hQal hal1 hLV
  have hal0 : al ≠ 0 := by
    intro h; rw [h, norm_zero] at hQal; exact absurd hQal (not_lt.mpr (norm_nonneg _))
  have hnorm : ‖al⁻¹‖ = ‖al‖⁻¹ := norm_inv al
  have hpos : 0 < ‖al‖ := norm_pos_iff.mpr hal0
  have hev : ((LU * C * (1 - (Polynomial.C (Q : PadicAlgCl p) * X) ^ N)) ^ s).eval al⁻¹ = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, eval_mul, hLV, zero_mul]
  rw [eval_pow] at hev
  have hb := eq_zero_of_pow_eq_zero hev
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_C, eval_X] at hb
  rcases mul_eq_zero.mp hb with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exfalso
      have := hC _ h'
      rw [hnorm] at this
      have : ‖al‖ = 1 := by
        have h2 := congrArg (·⁻¹) this
        simpa using h2
      exact absurd this (ne_of_lt hal1)
  · exfalso
    have hlt : ‖(Q : PadicAlgCl p) * al⁻¹‖ < 1 := by
      rw [norm_mul, hnorm]
      rw [← div_eq_mul_inv, div_lt_one hpos]
      exact hQal
    have hp : ‖((Q : PadicAlgCl p) * al⁻¹) ^ N‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
    have h1 : ((Q : PadicAlgCl p) * al⁻¹) ^ N = 1 := by
      have := sub_eq_zero.mp h
      exact this.symm
    rw [h1, norm_one] at hp
    exact lt_irrefl _ hp

end ValuationStatement
end G
end PadicSections

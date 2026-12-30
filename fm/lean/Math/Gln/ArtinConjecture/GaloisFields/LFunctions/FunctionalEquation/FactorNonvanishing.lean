import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.FunctionalEquation
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.ArchimedeanFactor
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.CodiscreteIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.MeromorphicFactors
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.feC

lemma ofReal_cpow_eq_exp_mul_log₂ {Q : ℝ} (hQ : 0 < Q) (z : ℂ) : (Q : ℂ) ^ z = exp (z * (Real.log Q : ℂ)) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hQ.ne'), ← ofReal_log hQ.le, mul_comm]

lemma gammaProduct_ne_zero_of_re_pos (μ : Multiset ℂ) (hμ : ∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) {u : ℂ} (hu : 0 < u.re) :
    ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u ≠ 0 := by
  rw [gammaProduct_eq_prod_complexGamma]
  apply Multiset.prod_ne_zero
  simp only [Multiset.mem_map, not_exists, not_and]
  intro m hm h
  have hre : 0 < (1 / 2 + u + m).re := by
    have := hμ m hm
    simp only [add_re, div_ofNat_re, one_re]
    linarith
  rw [Gammaℂ_def] at h
  have h2 : (2 * (Real.pi : ℂ)) ^ (-(1 / 2 + u + m)) ≠ 0 := by
    apply cpow_ne_zero_iff_of_exponent_ne_zero _ |>.mpr
    · exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith [hμ m hm]
  exact mul_ne_zero (mul_ne_zero two_ne_zero h2) (Gamma_ne_zero_of_re_pos hre) h

lemma E_ne_zero {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (hq : ∀ i, 2 ≤ qq i) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) {u : ℂ} (hu : 0 < u.re) :
    (∏ i, (1 - α i * (qq i : ℂ) ^ (-u))⁻¹) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  apply inv_ne_zero
  have hq1 : (1 : ℝ) < qq i := by exact_mod_cast (by linarith [hq i] : 1 < qq i)
  have hn : ‖(qq i : ℂ) ^ (-u)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos (by linarith [hq i])]
    apply Real.rpow_lt_one_of_one_lt_of_neg hq1
    simp; exact hu
  have ha : ‖α i‖ ≤ 1 := (hα i).trans (Real.rpow_le_one_of_one_le_of_nonpos hq1.le (by linarith))
  have hlt : ‖α i * (qq i : ℂ) ^ (-u)‖ < 1 := by
    rw [norm_mul]
    calc ‖α i‖ * ‖(qq i : ℂ) ^ (-u)‖ ≤ 1 * ‖(qq i : ℂ) ^ (-u)‖ :=
          mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hn
  intro h0
  have : α i * (qq i : ℂ) ^ (-u) = 1 := by linear_combination -h0
  rw [this, norm_one] at hlt
  exact lt_irrefl _ hlt

end ArtinGaloisProofs.feC

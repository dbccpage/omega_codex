import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.GammaProducts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.ConstantArgument
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.a13
open ArtinGalois.InducedOftenGood

lemma norm_natCast_cpow_eq_rpow_re_of_two_le (q : ℕ) (hq : 2 ≤ q) (z : ℂ) : ‖(q : ℂ) ^ z‖ = (q : ℝ) ^ z.re :=
  Complex.norm_natCast_cpow_of_pos (by omega) z

lemma norm_ofReal_cpow_of_pos (Q : ℝ) (hQ : 0 < Q) (z : ℂ) : ‖(Q : ℂ) ^ z‖ = Q ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hQ z

lemma alpha_le (q : ℕ) (hq : 2 ≤ q) (ϑ : ℝ) (hϑ : 0 < ϑ) (a : ℂ) (ha : ‖a‖ ≤ (q : ℝ) ^ (-ϑ)) :
    ‖a‖ ≤ (2 : ℝ) ^ (-ϑ) := by
  refine ha.trans (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hq) (by linarith))

lemma two_rpow_lt (ϑ : ℝ) (hϑ : 0 < ϑ) : (2 : ℝ) ^ (-ϑ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

lemma term_small (q : ℕ) (hq : 2 ≤ q) (ϑ : ℝ) (hϑ : 0 < ϑ) (a : ℂ) (ha : ‖a‖ ≤ (q : ℝ) ^ (-ϑ)) (z : ℂ)
    (hz : 0 ≤ z.re) : ‖a * (q : ℂ) ^ (-z)‖ ≤ (2 : ℝ) ^ (-ϑ) := by
  rw [norm_mul, norm_natCast_cpow_eq_rpow_re_of_two_le q hq]
  have h1 : (q : ℝ) ^ (-z).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ q)) (by simp; linarith)
  have h2 := alpha_le q hq ϑ hϑ a ha
  have h3 : 0 ≤ (q : ℝ) ^ (-z).re := by positivity
  nlinarith [norm_nonneg a]

lemma one_sub_ne (x : ℂ) (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h
  have : x = 1 := by linear_combination -h
  rw [this, norm_one] at hx; exact lt_irrefl _ hx

lemma norm_prod_one_sub_inv_le {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (hq : ∀ i, 2 ≤ qq i) (ϑ : ℝ) (hϑ : 0 < ϑ)
    (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖∏ i, (1 - α i * (qq i : ℂ) ^ (-z))⁻¹‖ ≤ (1 - (2 : ℝ) ^ (-ϑ))⁻¹ ^ J := by
  have hr := two_rpow_lt ϑ hϑ
  rw [norm_prod]
  calc ∏ i, ‖(1 - α i * (qq i : ℂ) ^ (-z))⁻¹‖ ≤ ∏ _i : Fin J, (1 - (2 : ℝ) ^ (-ϑ))⁻¹ := by
        apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        intro i _
        have hs := term_small (qq i) (hq i) ϑ hϑ (α i) (hα i) z hz
        have hlow : 1 - (2 : ℝ) ^ (-ϑ) ≤ ‖1 - α i * (qq i : ℂ) ^ (-z)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (α i * (qq i : ℂ) ^ (-z))
          rw [norm_one] at this; linarith
        rw [norm_inv]
        exact inv_anti₀ (by linarith) hlow
    _ = (1 - (2 : ℝ) ^ (-ϑ))⁻¹ ^ J := by simp

lemma e_le {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (hq : ∀ i, 2 ≤ qq i) (ϑ : ℝ) (hϑ : 0 < ϑ)
    (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (qmax : ℕ) (hqm : ∀ i, qq i ≤ qmax) (M : ℕ) (z : ℂ)
    (hz : z.re = -(M : ℝ)) :
    ‖∏ i, (1 - α i * (qq i : ℂ) ^ (-z))‖ ≤ (1 + (qmax : ℝ) ^ M) ^ J := by
  have hr := two_rpow_lt ϑ hϑ
  rw [norm_prod]
  calc ∏ i, ‖1 - α i * (qq i : ℂ) ^ (-z)‖ ≤ ∏ _i : Fin J, (1 + (qmax : ℝ) ^ M) := by
        apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        intro i _
        have ha := alpha_le (qq i) (hq i) ϑ hϑ (α i) (hα i)
        have hqpow : ‖(qq i : ℂ) ^ (-z)‖ ≤ (qmax : ℝ) ^ M := by
          rw [norm_natCast_cpow_eq_rpow_re_of_two_le _ (hq i), show (-z).re = (M : ℝ) by simp [hz], Real.rpow_natCast]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hqm i) M
        calc ‖1 - α i * (qq i : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖α i * (qq i : ℂ) ^ (-z)‖ := norm_sub_le _ _
          _ ≤ 1 + (qmax : ℝ) ^ M := by
            rw [norm_one, norm_mul]
            have : ‖α i‖ ≤ 1 := by linarith
            nlinarith [norm_nonneg (α i), norm_nonneg ((qq i : ℂ) ^ (-z))]
    _ = (1 + (qmax : ℝ) ^ M) ^ J := by simp

lemma e_cancel {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (hq : ∀ i, 2 ≤ qq i) (ϑ : ℝ) (hϑ : 0 < ϑ)
    (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (z : ℂ) (hz : 0 ≤ z.re) :
    (∏ i, (1 - α i * (qq i : ℂ) ^ (-z))⁻¹) * (∏ i, (1 - α i * (qq i : ℂ) ^ (-z))) = 1 := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  apply inv_mul_cancel₀
  apply one_sub_ne
  exact lt_of_le_of_lt (term_small (qq i) (hq i) ϑ hϑ (α i) (hα i) z hz) (two_rpow_lt ϑ hϑ)

lemma ofReal_cpow_mul_cpow_neg (Q : ℝ) (hQ : 0 < Q) (z : ℂ) : (Q : ℂ) ^ z * (Q : ℂ) ^ (-z) = 1 := by
  rw [Complex.cpow_neg]
  apply mul_inv_cancel₀
  rw [Ne, Complex.cpow_eq_zero_iff]
  intro h; exact hQ.ne' (by exact_mod_cast h.1)

theorem im_eq_zero_on_axis_of_functionalEquation (Q : ℝ) (hQ : 0 < Q) (μ : Multiset ℂ) (hμ : ∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) {J : ℕ} (α : Fin J → ℂ)
    (qq : Fin J → ℕ) (hq : ∀ i, 2 ≤ qq i) (ϑ : ℝ) (hϑ : 0 < ϑ) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ))
    (G : ℂ → ℂ) (ω : ℂ) (hω : ‖ω‖ = 1) (hFE : FEs Q μ α qq G ω) :
    ∃ θ : ℝ, ∀ y : ℝ, (Complex.exp (-(θ * Complex.I)) * ((Q : ℂ) ^ (y * Complex.I) * ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ (y * Complex.I) *
      (∏ i, (1 - α i * (qq i : ℂ) ^ (-(y * Complex.I)))⁻¹) * G (y * Complex.I))).im = 0 := by
  refine arg_const (fun y => Lam Q μ α qq G (y * Complex.I)) ω hω (fun y => ?_)
  set u : ℂ := y * Complex.I with hu
  have hre : u.re = -((0 : ℕ) : ℝ) := by simp [hu]
  have hcu : -(starRingEnd ℂ) u = u := by simp [hu]
  have hGu := hFE u (by rw [hre]; simp)
  rw [hcu] at hGu
  set L := Lam Q μ α qq G u with hL
  set P := ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u with hP
  set Ei := ∏ i, (1 - α i * (qq i : ℂ) ^ (-u))⁻¹ with hEi
  set Eu := ∏ i, (1 - α i * (qq i : ℂ) ^ (-u)) with hEu
  have hP0 : P ≠ 0 := gammaProduct_ne_zero_of_re_nonneg μ u (by rw [hre]; simp) hμ
  have h1 := ofReal_cpow_mul_cpow_neg Q hQ u
  have h2 : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0
  have h3 : Ei * Eu = 1 := e_cancel α qq hq ϑ hϑ hα u (by rw [hre]; simp)
  show L = ω * (starRingEnd ℂ) L
  calc L = (Q : ℂ) ^ u * P * Ei * G u := rfl
    _ = (Q : ℂ) ^ u * P * Ei * (ω * (starRingEnd ℂ) L * Eu * (Q : ℂ) ^ (-u) * P⁻¹) := by rw [hGu]
    _ = ω * (starRingEnd ℂ) L * (((Q : ℂ) ^ u * (Q : ℂ) ^ (-u)) * (P * P⁻¹) * (Ei * Eu)) := by ring
    _ = ω * (starRingEnd ℂ) L := by rw [h1, h2, h3]; ring

end ArtinGaloisProofs.a13

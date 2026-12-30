import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.LocalFactors
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.a13
open ArtinGalois.InducedOftenGood

lemma two_pi_cpow_le (z : ℂ) (hz : z.re ≤ 0) : ‖(2 * Real.pi : ℂ) ^ z‖ ≤ 1 := by
  have hpi := Real.pi_gt_three
  rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, norm_ofReal_cpow_of_pos _ (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hz

lemma scaledPochhammer_le (u m : ℂ) (Bm : ℝ) (hBm0 : 0 ≤ Bm) (hm : ‖m‖ ≤ Bm) (M : ℕ) :
    ‖(2 * Real.pi : ℂ) ^ (-((2 * M : ℕ) : ℂ)) * ∏ j ∈ Finset.range (2 * M), (1 / 2 + u + m + j)‖ ≤
      (1 + Bm + 2 * M) ^ (2 * M) * (1 + ‖u‖) ^ (2 * M) := by
  rw [norm_mul, norm_prod]
  have h1 : ‖(2 * Real.pi : ℂ) ^ (-((2 * M : ℕ) : ℂ))‖ ≤ 1 := two_pi_cpow_le _ (by simp)
  have h2 : ∏ j ∈ Finset.range (2 * M), ‖1 / 2 + u + m + (j : ℂ)‖ ≤
      ∏ _j ∈ Finset.range (2 * M), ((1 + Bm + 2 * M) * (1 + ‖u‖)) := by
    apply Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
    intro j hj
    have hj' : (j : ℝ) ≤ 2 * M := by
      have := Finset.mem_range.mp hj; exact_mod_cast this.le
    have e1 : ‖1 / 2 + u + m + (j : ℂ)‖ ≤ 1 / 2 + ‖u‖ + ‖m‖ + j := by
      calc ‖1 / 2 + u + m + (j : ℂ)‖ ≤ ‖1 / 2 + u + m‖ + ‖(j : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖1 / 2 + u‖ + ‖m‖ + ‖(j : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖(1 / 2 : ℂ)‖ + ‖u‖ + ‖m‖ + ‖(j : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ = 1 / 2 + ‖u‖ + ‖m‖ + j := by
          rw [Complex.norm_natCast]; norm_num
    have hu0 := norm_nonneg u
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  rw [Finset.prod_const, Finset.card_range, mul_pow] at h2
  have h3 : 0 ≤ ∏ j ∈ Finset.range (2 * M), ‖1 / 2 + u + m + (j : ℂ)‖ :=
    Finset.prod_nonneg fun j _ => norm_nonneg _
  calc ‖(2 * Real.pi : ℂ) ^ (-((2 * M : ℕ) : ℂ))‖ * ∏ j ∈ Finset.range (2 * M), ‖1 / 2 + u + m + (j : ℂ)‖
      ≤ 1 * ((1 + Bm + 2 * M) ^ (2 * M) * (1 + ‖u‖) ^ (2 * M)) := mul_le_mul h1 h2 h3 zero_le_one
    _ = _ := one_mul _

theorem line_bound (Q : ℝ) (hQ : 0 < Q) (μ : Multiset ℂ) (hμ : ∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) {J : ℕ} (α : Fin J → ℂ)
    (qq : Fin J → ℕ) (hq : ∀ i, 2 ≤ qq i) (ϑ : ℝ) (hϑ : 0 < ϑ) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ))
    (qmax : ℕ) (hqm : ∀ i, qq i ≤ qmax) (G : ℂ → ℂ) (ω : ℂ) (hω : ‖ω‖ = 1) (hFE : FEs Q μ α qq G ω)
    (A₁ : ℝ) (hA₁ : ∀ u : ℂ, 1 ≤ u.re → ‖G u‖ ≤ A₁) (Bm : ℝ) (hBm0 : 0 ≤ Bm) (hBm : ∀ m ∈ μ, ‖m‖ ≤ Bm)
    (M : ℕ) (hM : 1 ≤ M) (u : ℂ) (hu : u.re = -(M : ℝ)) :
    ‖G u‖ ≤ (Q ^ M * Q ^ M) * (((1 + Bm + 2 * M) ^ (2 * M) * (1 + ‖u‖) ^ (2 * M)) ^ μ.card *
      ((1 - (2 : ℝ) ^ (-ϑ))⁻¹ ^ J * A₁) * (1 + (qmax : ℝ) ^ M) ^ J) := by
  set v : ℂ := u + ((2 * M : ℕ) : ℂ) with hvdef
  have hv : -(starRingEnd ℂ) u = v := by
    apply Complex.ext <;> simp [hvdef, hu] <;> ring
  have hvre : v.re = (M : ℝ) := by simp [hvdef, hu]; ring
  have hGu := hFE u (by rw [hu]; simp)
  rw [hv] at hGu
  set P := (μ.map fun m => (2 * Real.pi : ℂ) ^ (-((2 * M : ℕ) : ℂ)) *
      ∏ j ∈ Finset.range (2 * M), (1 / 2 + u + m + j)).prod with hPdef
  have hLam : Lam Q μ α qq G v = (Q : ℂ) ^ v * ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ v *
      (∏ i, (1 - α i * (qq i : ℂ) ^ (-v))⁻¹) * G v := by
    simp only [Lam]
  have hinv : (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u)⁻¹ = (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ v)⁻¹ * P := by rw [hvdef, hPdef]; exact gammaProduct_inv_eq_shift μ u M
  have hg : ‖ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (gammaProduct_ne_zero_of_re_nonneg μ v (by rw [hvre]; positivity) hμ)
  have hQv : ‖(Q : ℂ) ^ v‖ = Q ^ M := by rw [norm_ofReal_cpow_of_pos Q hQ, hvre, Real.rpow_natCast]
  have hQu : ‖(Q : ℂ) ^ (-u)‖ = Q ^ M := by
    rw [norm_ofReal_cpow_of_pos Q hQ, show (-u).re = (M : ℝ) by simp [hu], Real.rpow_natCast]
  have key : ‖G u‖ = (Q ^ M * Q ^ M) * (‖P‖ * (‖∏ i, (1 - α i * (qq i : ℂ) ^ (-v))⁻¹‖ * ‖G v‖) *
      ‖∏ i, (1 - α i * (qq i : ℂ) ^ (-u))‖) := by
    rw [hGu, hinv, hLam]
    simp only [norm_mul, norm_inv, Complex.norm_conj, hω, hQv, hQu]
    field_simp
  rw [key]
  have hPb : ‖P‖ ≤ ((1 + Bm + 2 * M) ^ (2 * M) * (1 + ‖u‖) ^ (2 * M)) ^ μ.card :=
    norm_prod_map_le μ _ _ (by positivity) fun m hm => scaledPochhammer_le u m Bm hBm0 (hBm m hm) M
  have hEi := norm_prod_one_sub_inv_le α qq hq ϑ hϑ hα v (by rw [hvre]; positivity)
  have hGv := hA₁ v (by rw [hvre]; exact_mod_cast hM)
  have hEu := e_le α qq hq ϑ hϑ hα qmax hqm M u hu
  have hr := two_rpow_lt ϑ hϑ
  have hB1 : 0 ≤ (1 - (2 : ℝ) ^ (-ϑ))⁻¹ ^ J := pow_nonneg (inv_nonneg.mpr (by linarith)) _
  have s1 := mul_le_mul hEi hGv (norm_nonneg _) hB1
  have s2 := mul_le_mul hPb s1 (by positivity) (le_trans (norm_nonneg _) hPb)
  have s3 := mul_le_mul s2 hEu (norm_nonneg _) (le_trans (by positivity) s2)
  exact mul_le_mul_of_nonneg_left s3 (by positivity)

end ArtinGaloisProofs.a13

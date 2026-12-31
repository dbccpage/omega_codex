import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.IntegrandMeasurable
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

theorem norm_kk_le_mul_rpow_neg (G : ℂ → ℂ) (hG : ∀ α : ℂ, 0 < α.re → kk α = G α / α) (Kk : ℝ) (rr : ℕ)
    (hGb : ∀ α : ℂ, |α.re| ≤ 1 → ‖G α‖ ≤ Kk * (1 + ‖α‖) ^ (-(rr : ℝ))) (ι : ℝ) (hι : 0 < ι) (hι1 : 4 * ι ≤ 1)
    (q : ℝ) (hq : q ≤ rr) (x : ℝ) :
    ‖kk (((4 * ι : ℝ) : ℂ) + x * I)‖ ≤ Kk / (4 * ι) * (1 + |x|) ^ (-q) := by
  set α : ℂ := ((4 * ι : ℝ) : ℂ) + x * I
  have hre : α.re = 4 * ι := by simp [α]
  have him : α.im = x := by simp [α]
  rw [hG α (by rw [hre]; linarith), norm_div]
  have hα : 4 * ι ≤ ‖α‖ := by rw [← hre]; exact Complex.re_le_norm α
  have hx : |x| ≤ ‖α‖ := by rw [← him]; exact Complex.abs_im_le_norm α
  have hGa := hGb α (by rw [hre, abs_of_pos (by linarith)]; exact hι1)
  have hK : 0 ≤ Kk := by
    have := (norm_nonneg _).trans hGa
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have h1 : (1 + ‖α‖) ^ (-(rr : ℝ)) ≤ (1 + |x|) ^ (-q) := by
    calc (1 + ‖α‖) ^ (-(rr : ℝ)) ≤ (1 + |x|) ^ (-(rr : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by simp)
      _ ≤ (1 + |x|) ^ (-q) := Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) (by linarith)
  calc ‖G α‖ / ‖α‖ ≤ Kk * (1 + |x|) ^ (-q) / (4 * ι) := by
        refine div_le_div₀ (by positivity) (hGa.trans (mul_le_mul_of_nonneg_left h1 hK)) (by positivity) hα
    _ = Kk / (4 * ι) * (1 + |x|) ^ (-q) := by ring

theorem Q_eq (T e : ℝ) (hT : 1 < T) (x : ℝ) :
    ‖((T ^ e : ℝ) : ℂ) ^ (((4 * (1 / Real.log T) : ℝ) : ℂ) + x * I)‖ = Real.exp (4 * e) := by
  have hT0 : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos hT
  rw [norm_cpow_eq_rpow_re_of_pos (Real.rpow_pos_of_pos hT0 e)]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
  rw [← Real.rpow_mul hT0.le, Real.rpow_def_of_pos hT0]
  congr 1
  field_simp

end ArtinGaloisProofs.A6Rest

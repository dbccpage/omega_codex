import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.PairSeriesContinuation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean

theorem line_norm_le (y t : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) : ‖(y : ℂ) + t * I‖ ≤ 1 + |t| := by
  calc ‖(y : ℂ) + t * I‖ ≤ ‖(y : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    _ = |y| + |t| := by simp [Complex.norm_real]
    _ ≤ 1 + |t| := by rw [abs_of_nonneg hy]; linarith

theorem line_norm_ge (y t : ℝ) : |t| ≤ ‖(y : ℂ) + t * I‖ := by
  have := Complex.abs_im_le_norm ((y : ℂ) + t * I); simpa using this

theorem line_norm_ge' (y t : ℝ) : |y| ≤ ‖(y : ℂ) + t * I‖ := by
  have := Complex.abs_re_le_norm ((y : ℂ) + t * I); simpa using this

theorem rpow_mono_exp {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

set_option maxHeartbeats 800000 in
theorem weight_le_conductor_power (y t c : ℝ) (Eg A1 A2 : ℂ) (Res : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1 / 4)
    (q Kw Ke Kb CA Cb : ℝ) (hq : 0 ≤ q) (hKw : 0 ≤ Kw) (hKe : 0 ≤ Ke) (hKb : 0 < Kb) (hc1 : 1 ≤ c)
    (hW : ‖Eg‖ ≤ Kw * (c * (1 + ‖(y : ℂ) + t * I‖)) ^ (-q))
    (hA1 : ‖A1‖ ≤ Ke * ‖-2 * ((y : ℂ) + t * I) + 1‖ * (c * (1 + ‖-2 * ((y : ℂ) + t * I)‖)) ^ (CA * (2 * y) + 1))
    (hA2 : ‖A2‖ ≤ Ke * ‖2 * ((y : ℂ) + t * I) + 1‖ * (c * (1 + ‖2 * ((y : ℂ) + t * I)‖)) ^ ((1 : ℝ)))
    (hR : Kb * (c * c * (1 + |(0 : ℝ)|)) ^ (-Cb) ≤ Res) :
    ‖Eg * (A1 / (-((y : ℂ) + t * I))) * (A2 / ((y : ℂ) + t * I)) / (Res : ℂ)‖ ≤
      (Kw * Ke ^ 2 * Kb⁻¹ * y⁻¹ ^ 2 * 3 ^ q) * (3 * (c * (1 + |t|))) ^ (|CA| * (2 * y) + 1 + 3 + 2 * |Cb|) *
        (3 * (c * (1 + |t|))) ^ (-q) := by
  set s : ℂ := (y : ℂ) + t * I with hs
  set v := 3 * (c * (1 + |t|)) with hv
  have hv1 : 1 ≤ v := by rw [hv]; nlinarith [abs_nonneg t]
  have hv0 : 0 < v := by linarith
  have hsn : ‖s‖ ≤ 1 + |t| := line_norm_le y t hy0.le (by linarith)
  have hsy : y ≤ ‖s‖ := by have := line_norm_ge' y t; rwa [abs_of_pos hy0] at this
  have hts : |t| ≤ ‖s‖ := line_norm_ge y t
  have hsp : 0 < ‖s‖ := by linarith
  have h1 : ‖-2 * s + 1‖ ≤ v := by
    calc ‖-2 * s + 1‖ ≤ ‖-2 * s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = 2 * ‖s‖ + 1 := by simp [norm_mul]
      _ ≤ v := by rw [hv]; nlinarith [abs_nonneg t]
  have h2 : ‖2 * s + 1‖ ≤ v := by
    calc ‖2 * s + 1‖ ≤ ‖2 * s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = 2 * ‖s‖ + 1 := by simp [norm_mul]
      _ ≤ v := by rw [hv]; nlinarith [abs_nonneg t]
  have hn2 : ‖-2 * s‖ = 2 * ‖s‖ := by simp [norm_mul]
  have hn2' : ‖2 * s‖ = 2 * ‖s‖ := by simp [norm_mul]
  have h3 : c * (1 + ‖-2 * s‖) ≤ v := by rw [hv, hn2]; nlinarith [abs_nonneg t]
  have h3' : 1 ≤ c * (1 + ‖-2 * s‖) := by rw [hn2]; nlinarith [norm_nonneg s]
  have h4 : c * (1 + ‖2 * s‖) ≤ v := by rw [hv, hn2']; nlinarith [abs_nonneg t]
  set E := |CA| * (2 * y) + 1 with hE
  clear_value E
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hA1' : ‖A1‖ ≤ Ke * v * v ^ E := by
    refine hA1.trans ?_
    have e1 : (c * (1 + ‖-2 * s‖)) ^ (CA * (2 * y) + 1) ≤ v ^ E :=
      (rpow_mono_exp h3' (by rw [hE]; nlinarith [le_abs_self CA])).trans
        (Real.rpow_le_rpow (by linarith) h3 hE0)
    have hpos : 0 ≤ (c * (1 + ‖-2 * s‖)) ^ (CA * (2 * y) + 1) := Real.rpow_nonneg (by linarith) _
    calc Ke * ‖-2 * s + 1‖ * (c * (1 + ‖-2 * s‖)) ^ (CA * (2 * y) + 1)
        ≤ Ke * v * (c * (1 + ‖-2 * s‖)) ^ (CA * (2 * y) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hKe) hpos
      _ ≤ Ke * v * v ^ E := mul_le_mul_of_nonneg_left e1 (by positivity)
  have hA2' : ‖A2‖ ≤ Ke * v * v := by
    refine hA2.trans ?_
    rw [Real.rpow_one]
    have : 0 ≤ c * (1 + ‖2 * s‖) := by positivity
    calc Ke * ‖2 * s + 1‖ * (c * (1 + ‖2 * s‖)) ≤ Ke * v * (c * (1 + ‖2 * s‖)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hKe) this
      _ ≤ Ke * v * v := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hW' : ‖Eg‖ ≤ Kw * 3 ^ q * v ^ (-q) := by
    refine hW.trans ?_
    have hb : c * (1 + |t|) ≤ c * (1 + ‖s‖) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hb1 : 0 < c * (1 + |t|) := by positivity
    have e2 : Kw * (c * (1 + |t|)) ^ (-q) = Kw * 3 ^ q * v ^ (-q) := by
      rw [hv, Real.mul_rpow (by norm_num) hb1.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
      have h3q : (0 : ℝ) < 3 ^ q := by positivity
      field_simp
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb1 hb (by linarith)) hKw).trans_eq e2
  have h10 : (1 : ℝ) + |(0 : ℝ)| = 1 := by simp
  have hc2 : 1 ≤ c * c * (1 + |(0 : ℝ)|) := by rw [h10, mul_one]; exact one_le_mul_of_one_le_of_one_le hc1 hc1
  have hlow : Kb * v ^ (-(2 * |Cb|)) ≤ Res := by
    refine le_trans ?_ hR
    refine mul_le_mul_of_nonneg_left ?_ hKb.le
    have e3 : v ^ (-(2 * |Cb|)) = (v ^ 2) ^ (-|Cb|) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]; ring_nf
    have hcv : c * c * (1 + |(0 : ℝ)|) ≤ v ^ 2 := by
      rw [h10, mul_one, hv]
      have : c ≤ 3 * (c * (1 + |t|)) := by nlinarith [abs_nonneg t]
      nlinarith
    rw [e3]
    exact (Real.rpow_le_rpow_of_nonpos (by linarith) hcv (by linarith [abs_nonneg Cb])).trans
      (rpow_mono_exp hc2 (by linarith [le_abs_self Cb]))
  have hpos : 0 < Kb * v ^ (-(2 * |Cb|)) := by positivity
  have hRp : 0 < Res := lt_of_lt_of_le hpos hlow
  have hRes : Res⁻¹ ≤ Kb⁻¹ * v ^ (2 * |Cb|) :=
    (inv_anti₀ hpos hlow).trans_eq (by rw [mul_inv, Real.rpow_neg hv0.le, inv_inv])
  have hnorm : ‖Eg * (A1 / (-s)) * (A2 / s) / (Res : ℂ)‖ = ‖Eg‖ * ‖A1‖ * ‖A2‖ * (‖s‖⁻¹ ^ 2 * Res⁻¹) := by
    rw [norm_div, norm_mul, norm_mul, norm_div, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hRp.le]
    field_simp
  rw [hnorm]
  have hsi : ‖s‖⁻¹ ^ 2 ≤ y⁻¹ ^ 2 := by
    have := inv_anti₀ hy0 hsy
    exact pow_le_pow_left₀ (by positivity) this 2
  have hvE : v * v ^ E * (v * v) * v ^ (2 * |Cb|) = v ^ (|CA| * (2 * y) + 1 + 3 + 2 * |Cb|) := by
    have h3 : v ^ (3 : ℝ) = v ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast v 3
    rw [show |CA| * (2 * y) + 1 + 3 + 2 * |Cb| = E + 2 * |Cb| + 3 by rw [hE]; ring,
      Real.rpow_add hv0, Real.rpow_add hv0, h3]
    ring
  calc ‖Eg‖ * ‖A1‖ * ‖A2‖ * (‖s‖⁻¹ ^ 2 * Res⁻¹)
      ≤ (Kw * 3 ^ q * v ^ (-q)) * (Ke * v * v ^ E) * (Ke * v * v) * (y⁻¹ ^ 2 * (Kb⁻¹ * v ^ (2 * |Cb|))) := by
        gcongr
    _ = (Kw * Ke ^ 2 * Kb⁻¹ * y⁻¹ ^ 2 * 3 ^ q) * (v * v ^ E * (v * v) * v ^ (2 * |Cb|)) * v ^ (-q) := by ring
    _ = _ := by rw [hvE, hE]
end ArtinGaloisProofs.a12_fin5z

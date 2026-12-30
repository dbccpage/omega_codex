import Gln.ForMathlib.Complex.Holomorphic.LogDerivBound
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.ForMathlib.LFunction.Dedekind.Completed
import Gln.ForMathlib.LFunction.Hecke.GammaFactor
later_mathlib

open Complex Filter LSeries Topology

namespace NumberField

variable (F : Type*) [Field F] [NumberField F] {s : ℂ}

noncomputable def entireZeta : ℂ → ℂ :=
  dslope (fun s : ℂ => dedekindXi F s * (dedekindGammaFactor F s)⁻¹) 0

def RiemannHypothesis : Prop := ∀ s : ℂ, dedekindXi F s = 0 → s.re = 1 / 2

@[fun_prop]
theorem differentiable_entireZeta : Differentiable ℂ (entireZeta F) :=
  differentiableOn_univ.1 <| (differentiableOn_dslope univ_mem).2
    ((differentiable_dedekindXi F).mul (differentiable_inv_dedekindGammaFactor F)).differentiableOn

theorem dedekindXi_eq_mul_entireZeta (hs : 0 < s.re) :
    dedekindXi F s = s * dedekindGammaFactor F s * entireZeta F s := by
  have gamma_ne := dedekindGammaFactor_ne_zero_of_re_pos F hs
  have ne := ne_zero_of_re_pos hs
  have quotient : entireZeta F s = dedekindXi F s * (dedekindGammaFactor F s)⁻¹ / s := by
    simp [entireZeta, dslope_of_ne _ ne, slope_def_field, dedekindGammaFactor_zero]
  rw [quotient]
  field

variable {F} in
theorem dedekindXi_eq_zero_iff (hs : 0 < s.re) : dedekindXi F s = 0 ↔ entireZeta F s = 0 := by
  simp [dedekindXi_eq_mul_entireZeta F hs, dedekindGammaFactor_ne_zero_of_re_pos F hs,
    ne_zero_of_re_pos hs]

theorem entireZeta_eq_sub_one_mul_dedekindZeta (hs : 1 < s.re) :
    entireZeta F s = (s - 1) * dedekindZeta F s := by
  have pos := one_pos.trans hs
  refine mul_left_cancel₀
    (mul_ne_zero (ne_zero_of_re_pos pos) (dedekindGammaFactor_ne_zero_of_re_pos F pos)) ?_
  rw [← dedekindXi_eq_mul_entireZeta F pos, dedekindXi_eq F hs]
  ring

theorem entireZeta_eq_mul_exp (s : ℂ) (hs : 1 < s.re) :
    entireZeta F s = (s - 1) ^ (1 : ℤ) * ofLogDeriv (vonMangoldt F ·) s := by
  rw [entireZeta_eq_sub_one_mul_dedekindZeta F hs, dedekindZeta_eq_ofLogDeriv_vonMangoldt F hs,
    zpow_one]

theorem entireZeta_one_ne_zero : entireZeta F 1 ≠ 0 := by
  have limit : Tendsto (fun x : ℝ => entireZeta F x) (𝓝[>] 1) (𝓝 (dedekindZeta_residue F)) :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT F).congr' <| eventually_nhdsWithin_of_forall
      fun x hx => (entireZeta_eq_sub_one_mul_dedekindZeta F (s := x) hx).symm
  have continuous : ContinuousWithinAt (fun x : ℝ => entireZeta F x) (Set.Ioi 1) 1 :=
    ((differentiable_entireZeta F).continuous.comp continuous_ofReal).continuousWithinAt
  exact (tendsto_nhds_unique continuous limit).trans_ne (mod_cast dedekindZeta_residue_ne_zero F)

theorem entireZeta_ne_zero (hs : 1 ≤ s.re) : entireZeta F s ≠ 0 := fun zero => by
  obtain lt | eq := hs.lt_or_eq
  · simp [entireZeta_eq_mul_exp F s lt, sub_eq_zero, ne_of_apply_ne re (y := 1) lt.ne'] at zero
  obtain ⟨w, rfl⟩ : ∃ w, s = 1 + w := ⟨s - 1, by ring⟩
  have hw : w.re = 0 := by simpa using eq
  have hf := (differentiable_entireZeta F).continuous
  obtain ⟨g, hg, factor⟩ : ∃ g, Continuous g ∧ ∀ z, (z - (1 + w)) * g z = entireZeta F z :=
    ⟨_, continuousOn_univ.1 ((continuousOn_dslope univ_mem).2
      ⟨hf.continuousOn, differentiable_entireZeta F _⟩),
      by simpa [zero] using sub_smul_dslope (entireZeta F) (1 + w)⟩
  have bound (x : ℝ) (hx : 1 < x) : ‖(x + w - 1) ^ 4 * (x + 2 * w - 1)‖ ≤
      ‖(x - 1) * entireZeta F x ^ 3 * g (x + w) ^ 4 * entireZeta F (x + 2 * w)‖ := by
    let L := ofLogDeriv (vonMangoldt F ·)
    have value (z : ℂ) (hz : z.re = x) : entireZeta F z = (z - 1) * L z := by
      simpa using entireZeta_eq_mul_exp F z (hx.trans_eq hz.symm)
    have slope : (x - 1) * g (x + w) = (x + w - 1) * L (x + w) := by
      simpa using (factor _).trans (value (x + w) (by simp [hw]))
    calc _ ≤ _ * ‖L x ^ 3 * L (x + w) ^ 4 * L (x + 2 * w)‖ := le_mul_of_one_le_right (norm_nonneg _)
          (one_le_norm_ofLogDeriv_mul (isBigO_vonMangoldt F)
            (fun _ => Finset.sum_nonneg fun v _ => v.1.logNorm_pos.le) hx hw)
      _ = _ := by
          rw [← norm_mul, value x rfl, value (x + 2 * w) (by simp [hw])]
          grind
  have limit := le_on_closure (s := Set.Ioi 1) bound (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (x := 1) (by simp)
  obtain rfl : w = 0 := by simpa [-norm_mul, -Complex.norm_mul] using limit
  exact entireZeta_one_ne_zero F (by simpa using zero)

theorem norm_dedekindZeta_le {x : ℝ} (hx : 1 < x) (le : x ≤ s.re) :
    ‖dedekindZeta F s‖ ≤ ‖dedekindZeta F x‖ := by
  have at_s := hasSum_exp_neg_mul_degree_dedekindZeta F (hx.trans_le le)
  have at_x := hasSum_re (hasSum_exp_neg_mul_degree_dedekindZeta F (s := x) hx)
  refine (at_s.norm_le_of_bounded at_x fun a => ?_).trans (re_le_norm _)
  split_ifs with effective
  · have nonneg : 0 ≤ Divisor.degree a :=
      Finset.sum_nonneg fun v _ => zsmul_nonneg v.logNorm_pos.le (effective v)
    simpa [norm_exp, exp_re] using mul_le_mul_of_nonneg_right le nonneg
  · simp

theorem norm_dedekindXi_add_two_le (hs : 0 < s.re) (le : ‖s‖ ≤ 4) :
    ‖dedekindXi F (s + 2)‖ ≤
      5 * |(discr F : ℝ)| * ‖s * dedekindGammaFactor F s‖ * ‖dedekindZeta F (s + 2)‖ :=
  calc _ = ‖s + 2‖ * ‖s + 1‖ * (‖dedekindGammaFactor F (s + 2)‖ * ‖dedekindZeta F (s + 2)‖) := by
        rw [dedekindXi_eq F (by simpa using by linarith)]
        norm_num [add_sub_assoc]
    _ ≤ (4 + 2) * (4 + 1) * (|(discr F : ℝ)| / 6 * ‖s * dedekindGammaFactor F s‖ *
          ‖dedekindZeta F (s + 2)‖) := by
        gcongr
        · exact norm_add_le_of_le le Complex.norm_two.le
        · exact norm_add_le_of_le le norm_one.le
        · exact norm_dedekindGammaFactor_add_two_le F hs (by linarith)
    _ = _ := by ring

theorem norm_dedekindXi_six_le : ‖dedekindXi F 6‖ ≤ 5 / 3 * |(discr F : ℝ)| * ‖dedekindXi F 4‖ :=
  calc _ = ‖dedekindXi F (4 + 2)‖ := by norm_num
    _ ≤ 5 * |(discr F : ℝ)| * ‖4 * dedekindGammaFactor F 4‖ * ‖dedekindZeta F (4 : ℝ)‖ := by
        grw [norm_dedekindXi_add_two_le, norm_dedekindZeta_le F (x := 4)] <;> simp
    _ = _ := by
        norm_num [dedekindXi_eq]
        ring

theorem entireZeta_rat_ne_zero_of_mem_closedBall (hs : s ∈ Metric.closedBall (1 / 2 + 1) 1) :
    entireZeta ℚ s ≠ 0 := by
  let ξ := dedekindXi ℚ
  have right : 1 / 2 + 1 - s.re ≤ 1 := by
    simpa using (re_le_norm _).trans (mem_closedBall_iff_norm'.1 hs)
  have near : ‖s - 1‖ ≤ 2 := by
    grw [norm_sub_le_norm_sub_add_norm_sub s (1 / 2 + 1), mem_closedBall_iff_norm.1 hs]
    norm_num
  have pos : 0 < ‖ξ 1‖ := by simpa [ξ, dedekindXi_eq_zero_iff] using entireZeta_one_ne_zero ℚ
  have at_four : ‖ξ 4 - ξ 1‖ ≤ (3 + 1) * 3 / 30 * (‖ξ 6‖ - ‖ξ 1‖) :=
    norm_dedekindXi_sub_le ℚ (by norm_num) (by norm_num)
  have growth : ‖ξ 6‖ ≤ 5 / 3 * ‖ξ 4‖ := by simpa [discr_rat] using norm_dedekindXi_six_le ℚ
  have at_six : ‖ξ 6‖ ≤ 3 * ‖ξ 1‖ := by linarith [norm_sub_norm_le (ξ 4) (ξ 1)]
  have close : ‖ξ s - ξ 1‖ < ‖ξ 1‖ := by linarith [norm_dedekindXi_sub_le ℚ near (by norm_num)]
  rw [Ne, ← dedekindXi_eq_zero_iff (by linarith)]
  exact fun zero => by simp [ξ, zero] at close

theorem norm_dedekindXi_le (hs : ‖s - 1‖ ≤ 5) :
    ‖dedekindXi F s‖ ≤ 2 * |(discr F : ℝ)| * ‖dedekindXi F 4‖ :=
  calc _ ≤ ‖dedekindXi F 6‖ := by
        linarith [norm_dedekindXi_sub_le F hs le_rfl,
          norm_sub_norm_le (dedekindXi F s) (dedekindXi F 1)]
    _ ≤ _ := (norm_dedekindXi_six_le F).trans (by bound)

theorem norm_entireZeta_mul_le (hs : 0 < s.re) (le : ‖s‖ ≤ 4) :
    ‖entireZeta F s * dedekindXi F (s + 2)‖ ≤
      10 * |(discr F : ℝ)| ^ 2 * ‖entireZeta F 2 * dedekindXi F (2 + 2)‖ :=
  calc _ ≤ ‖entireZeta F s‖ * (5 * |(discr F : ℝ)| * ‖s * dedekindGammaFactor F s‖ *
          ‖dedekindZeta F (2 : ℝ)‖) := by
        grw [norm_mul, norm_dedekindXi_add_two_le F hs le,
          norm_dedekindZeta_le F one_lt_two (by simpa using hs.le)]
    _ = 5 * |(discr F : ℝ)| * ‖entireZeta F 2‖ * ‖dedekindXi F s‖ := by
        norm_num [dedekindXi_eq_mul_entireZeta F hs,
          entireZeta_eq_sub_one_mul_dedekindZeta F (s := 2)]
        ring
    _ ≤ 5 * |(discr F : ℝ)| * ‖entireZeta F 2‖ * (2 * |(discr F : ℝ)| * ‖dedekindXi F 4‖) := by
        grw [norm_dedekindXi_le F (by linarith [norm_sub_le s 1, norm_one (α := ℂ)])]
    _ = _ := by
        rw [norm_mul, two_add_two_eq_four]
        ring

variable {F} in
open Metric in
theorem RiemannHypothesis.norm_iteratedDeriv_logDeriv_entireZeta_le (hF : RiemannHypothesis F)
    (k : ℕ) :
    ‖iteratedDeriv k (logDeriv (entireZeta F)) 2‖ ≤
      (k + 1).factorial * (16 * Real.log (10 * |(discr F : ℝ)| ^ 2)) / (5 / 4) ^ k := by
  let η (z : ℂ) := dedekindXi F (z + 2)
  have one_le : 1 ≤ |(discr F : ℝ)| := mod_cast Int.one_le_abs (discr_ne_zero F)
  set C := 10 * |(discr F : ℝ)| ^ 2
  have right {z : ℂ} (hz : z ∈ ball 2 (3 / 2)) : 1 / 2 < z.re := by
    have close : 2 - z.re < 3 / 2 := by
      simpa using (re_le_norm _).trans_lt (mem_ball_iff_norm'.1 hz)
    linarith
  have ξ_ne {z : ℂ} (hz : 1 / 2 < z.re) : dedekindXi F z ≠ 0 := fun zero => hz.ne' (hF z zero)
  have zeta_ne (z) (hz : z ∈ ball 2 (3 / 2)) : entireZeta F z ≠ 0 :=
    (dedekindXi_eq_zero_iff (one_half_pos.trans (right hz))).not.1 (ξ_ne (right hz))
  have η_ne (z) (hz : z ∈ ball 2 (3 / 2)) : η z ≠ 0 := ξ_ne ((right hz).trans (by simp))
  have η_le (z) (hz : z ∈ ball 2 (3 / 2)) : ‖η z‖ ≤ C * ‖η 2‖ :=
    calc ‖η z‖ ≤ 2 * |(discr F : ℝ)| * ‖dedekindXi F 4‖ := norm_dedekindXi_le F <| by
          grw [add_sub_assoc, norm_add_le, norm_lt_of_mem_ball hz]
          norm_num
      _ ≤ C * ‖η 2‖ := by
          gcongr
          · nlinarith
          · norm_num [η]
  have bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ne : ∀ z ∈ ball 2 (3 / 2), f z ≠ 0)
      (le : ∀ z ∈ ball 2 (3 / 2), ‖f z‖ ≤ C * ‖f 2‖) : ContDiffAt ℂ k (logDeriv f) 2 ∧
      ‖iteratedDeriv k (logDeriv f) 2‖ ≤ (k + 1).factorial * (8 * Real.log C) / (5 / 4) ^ k :=
    ⟨((hf.analyticAt 2).deriv.div (hf.analyticAt 2) (ne 2 (by simp))).contDiffAt,
      (norm_iteratedDeriv_logDeriv_le (r := 5 / 4) (by nlinarith) hf.differentiableOn ne le
        (by norm_num) (by norm_num) k).trans_eq (by field)⟩
  have quotient : logDeriv (entireZeta F) =ᶠ[𝓝 2] logDeriv (entireZeta F * η) - logDeriv η := by
    filter_upwards [ball_mem_nhds 2 (by norm_num : (0 : ℝ) < 3 / 2)] with z hz
    simp [Pi.mul_def, CompatibilityTheory.logDeriv_mul z (zeta_ne z hz) (η_ne z hz) (by fun_prop) (by fun_prop)]
  obtain ⟨smooth, le⟩ := bound (f := entireZeta F * η) (by fun_prop)
    (by simp +contextual [zeta_ne, η_ne]) fun z hz => norm_entireZeta_mul_le F
      (by linarith [right hz]) (by linarith [norm_lt_of_mem_ball hz, Complex.norm_two])
  obtain ⟨smooth', le'⟩ := bound (by fun_prop) η_ne η_le
  rw [quotient.iteratedDeriv_eq, iteratedDeriv_sub smooth smooth']
  exact (norm_sub_le_of_le le le').trans_eq (by ring)

end NumberField

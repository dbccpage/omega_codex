import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
set_option autoImplicit false
open Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4e
open ArtinGalois.AW ArtinGalois.AW.Places

variable {B : Places}

theorem bar_bar (p : B.P) : bar (bar p) = p := by
  unfold bar
  split_ifs with h1 h2 h2 <;> first | rfl | (apply Subtype.ext; simp_all) | simp_all

theorem pairing_shift_star_eq_tsum (a b : B.P → ℂ) (w : ℂ) :
    pr (sh a w) (st b) = ∑' p, a p * conj (b p) * (nm p : ℂ) ^ (-w) := by
  unfold pr sh st
  congr 1
  funext p
  rw [bar_bar]
  ring

theorem norm_primePowerNorm_cpow_neg (p : B.P) (hq : 0 < nm p) (w : ℂ) : ‖(nm p : ℂ) ^ (-w)‖ = (nm p : ℝ) ^ (-w.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hq]
  simp

theorem term_le (a b : B.P → ℂ) (p : B.P) (hq : 0 < nm p) (y : ℝ) (w : ℂ) (hw : y < w.re) :
    ‖a p * conj (b p) * (nm p : ℂ) ^ (-w)‖ ≤ (‖sh a ((y / 2 : ℝ) : ℂ) p‖ ^ 2 + ‖sh b ((y / 2 : ℝ) : ℂ) p‖ ^ 2) / 2 := by
  have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast hq
  have hn : (0 : ℝ) < nm p := by exact_mod_cast hq
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_primePowerNorm_cpow_neg p hq]
  unfold sh
  rw [norm_mul, norm_mul, norm_primePowerNorm_cpow_neg p hq]
  have hy : ((nm p : ℝ)) ^ (-w.re) ≤ (nm p : ℝ) ^ (-((y / 2 : ℝ) : ℂ).re) * (nm p : ℝ) ^ (-((y / 2 : ℝ) : ℂ).re) := by
    rw [← Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le h1
    simp
    linarith
  have hpos : 0 ≤ (nm p : ℝ) ^ (-w.re) := by positivity
  set e := (nm p : ℝ) ^ (-((y / 2 : ℝ) : ℂ).re)
  have he : 0 ≤ e := by positivity
  calc ‖a p‖ * ‖b p‖ * (nm p : ℝ) ^ (-w.re) ≤ ‖a p‖ * ‖b p‖ * (e * e) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ ((‖a p‖ * e) ^ 2 + (‖b p‖ * e) ^ 2) / 2 := by nlinarith [sq_nonneg (‖a p‖ * e - ‖b p‖ * e)]

theorem hasDerivAt_term (c : ℂ) (n : ℕ) (hn : 0 < n) (z : ℂ) :
    HasDerivAt (fun w : ℂ => c * (n : ℂ) ^ (-w)) (-(c * (Complex.log n * (n : ℂ) ^ (-z)))) z := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : HasDerivAt (fun w : ℂ => -w) (-1) z := hasDerivAt_neg z
  have h3 := (h1.const_cpow (c := (n : ℂ)) (Or.inl h0)).const_mul c
  exact h3.congr_deriv (by ring)

theorem logDeriv_D (a b : B.P → ℂ) (hq : ∀ p : B.P, 0 < nm p)
    (ha : ∀ y > (0 : ℝ), Summable fun p => ‖sh a y p‖ ^ 2) (hb : ∀ y > (0 : ℝ), Summable fun p => ‖sh b y p‖ ^ 2)
    (z : ℂ) (hz : 0 < z.re) :
    HasSum (fun p => -(a p * conj (b p) * (Complex.log (nm p) * (nm p : ℂ) ^ (-z))))
      (logDeriv (fun w => D (sh a w) (st b)) z) := by
  have hU : IsOpen {w : ℂ | z.re / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hzU : z ∈ {w : ℂ | z.re / 2 < w.re} := by show z.re / 2 < z.re; linarith
  have hsum : Summable (fun p => (‖sh a ((z.re / 2 / 2 : ℝ) : ℂ) p‖ ^ 2 + ‖sh b ((z.re / 2 / 2 : ℝ) : ℂ) p‖ ^ 2) / 2) :=
    ((ha _ (by linarith)).add (hb _ (by linarith))).div_const 2
  have hF : ∀ p : B.P, DifferentiableOn ℂ (fun w : ℂ => a p * conj (b p) * (nm p : ℂ) ^ (-w))
      {w : ℂ | z.re / 2 < w.re} := fun p w _ =>
    (hasDerivAt_term (a p * conj (b p)) (nm p) (hq p) w).differentiableAt.differentiableWithinAt
  have hle : ∀ (p : B.P) (w : ℂ), w ∈ {w : ℂ | z.re / 2 < w.re} →
      ‖a p * conj (b p) * (nm p : ℂ) ^ (-w)‖ ≤ (‖sh a ((z.re / 2 / 2 : ℝ) : ℂ) p‖ ^ 2 + ‖sh b ((z.re / 2 / 2 : ℝ) : ℂ) p‖ ^ 2) / 2 :=
    fun p w hw => term_le a b p (hq p) (z.re / 2) w hw
  have hd := hasSum_deriv_of_summable_norm (F := fun p w => a p * conj (b p) * (nm p : ℂ) ^ (-w))
    (U := {w : ℂ | z.re / 2 < w.re}) (z := z) hsum hF hU hle hzU
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => ∑' p, a p * conj (b p) * (nm p : ℂ) ^ (-w)) z :=
    (differentiableOn_tsum_of_summable_norm (F := fun p w => a p * conj (b p) * (nm p : ℂ) ^ (-w))
      (U := {w : ℂ | z.re / 2 < w.re}) hsum hF hU hle).differentiableAt (hU.mem_nhds hzU)
  have hterm : (fun p => deriv (fun w : ℂ => a p * conj (b p) * (nm p : ℂ) ^ (-w)) z) =
      fun p => -(a p * conj (b p) * (Complex.log (nm p) * (nm p : ℂ) ^ (-z))) :=
    funext fun p => (hasDerivAt_term _ _ (hq p) z).deriv
  rw [hterm] at hd
  have hfun : (fun w => D (sh a w) (st b)) =
      fun w => Complex.exp (∑' p, a p * conj (b p) * (nm p : ℂ) ^ (-w)) := by
    funext w
    rw [← pairing_shift_star_eq_tsum]
    rfl
  have hl : logDeriv (fun w => D (sh a w) (st b)) z =
      deriv (fun w : ℂ => ∑' p, a p * conj (b p) * (nm p : ℂ) ^ (-w)) z := by
    rw [hfun, logDeriv_apply, deriv_cexp hdiff]
    field_simp
  rw [hl]
  exact hd
end ArtinGaloisProofs.a4e

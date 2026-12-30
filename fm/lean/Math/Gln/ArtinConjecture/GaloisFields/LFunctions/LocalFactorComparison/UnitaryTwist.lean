import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.UnramifiedCharacterLogarithm
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex
open LocalCorrespondence (lf WD)

def circ (z : ℂ) (hz : ‖z‖ = 1) : Circle := ⟨z, by simp [Submonoid.unitSphere, hz]⟩

lemma circ_coe (z : ℂ) (hz : ‖z‖ = 1) : ((circ z hz : Circle) : ℂ) = z := rfl

variable {x : LocalCorrespondence.LF}

lemma unit_norm_ne (y : x.Kˣ) : ‖(y : x.K)‖ ≠ 0 := norm_ne_zero_iff.2 y.ne_zero

lemma xi_norm (χ0 : x.Kˣ →* ℂˣ) (τ : ℝ) (y : x.Kˣ) :
    ‖(χ0 y : ℂ) / ‖(χ0 y : ℂ)‖ * Complex.exp (τ * Real.log ‖(y : x.K)‖ * I)‖ = 1 := by
  have h0 : ‖(χ0 y : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 (χ0 y).ne_zero
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self h0, one_mul]
  have : (τ : ℂ) * Real.log ‖(y : x.K)‖ * I = ((τ * Real.log ‖(y : x.K)‖ : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

def xiT (χ0 : x.Kˣ →* ℂˣ) (τ : ℝ) : x.Kˣ →* Circle where
  toFun y := circ _ (xi_norm χ0 τ y)
  map_one' := by
    apply Subtype.ext
    simp [circ]
  map_mul' y y' := by
    apply Subtype.ext
    show (χ0 (y * y') : ℂ) / ‖(χ0 (y * y') : ℂ)‖ * Complex.exp (τ * Real.log ‖((y * y' : x.Kˣ) : x.K)‖ * I) =
      ((χ0 y : ℂ) / ‖(χ0 y : ℂ)‖ * Complex.exp (τ * Real.log ‖(y : x.K)‖ * I)) *
      ((χ0 y' : ℂ) / ‖(χ0 y' : ℂ)‖ * Complex.exp (τ * Real.log ‖(y' : x.K)‖ * I))
    rw [map_mul, Units.val_mul, Units.val_mul, norm_mul, norm_mul, Real.log_mul (unit_norm_ne y) (unit_norm_ne y')]
    push_cast
    rw [show (τ : ℂ) * (Real.log ‖(y : x.K)‖ + Real.log ‖(y' : x.K)‖) * I =
      τ * Real.log ‖(y : x.K)‖ * I + τ * Real.log ‖(y' : x.K)‖ * I by ring, Complex.exp_add]
    field_simp

lemma coe_unitaryTwist (χ0 : x.Kˣ →* ℂˣ) (τ : ℝ) (y : x.Kˣ) :
    ((xiT χ0 τ y : Circle) : ℂ) = (χ0 y : ℂ) / ‖(χ0 y : ℂ)‖ * Complex.exp (τ * Real.log ‖(y : x.K)‖ * I) := rfl

lemma continuous_unitaryTwist (χ0 : x.Kˣ →* ℂˣ) (hχ0 : Continuous χ0) (τ : ℝ) : Continuous (xiT χ0 τ) := by
  have hc : Continuous (fun y : x.Kˣ => (χ0 y : ℂ)) := Units.continuous_val.comp hχ0
  have hn : Continuous (fun y : x.Kˣ => ‖(y : x.K)‖) := continuous_norm.comp Units.continuous_val
  refine Continuous.subtype_mk ?_ _
  refine (hc.div (continuous_ofReal.comp (continuous_norm.comp hc)) fun y => ?_).mul ?_
  · simp only [Function.comp_apply, ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
    exact (χ0 y).ne_zero
  · refine Complex.continuous_exp.comp ?_
    refine (continuous_const.mul (continuous_ofReal.comp (hn.log fun y => unit_norm_ne y))).mul continuous_const

lemma le_one_of_pow_bdd {y C : ℝ} (h : ∀ k : ℕ, y ^ k ≤ C) : y ≤ 1 := by
  by_contra hy
  push Not at hy
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hy
  linarith [h k]

lemma deg_pow (w : x.W) (j : ℕ) : LocalCorrespondence.LF.deg (w ^ j) = j * LocalCorrespondence.LF.deg w := by
  rw [← zpow_natCast, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_zpow]

lemma norm_det_eq_one_of_deg_eq_zero {m : ℕ} (V : WD x m) (w : x.W) (hw : LocalCorrespondence.LF.deg w = 0) : ‖(V.ρ w).det‖ = 1 := by
  obtain ⟨C, hC⟩ := ((ArtinGaloisProofs.SmallParameterLocalFactorBounds.finite_inertia V).image fun A => ‖A.det‖).bddAbove
  have hb : ∀ w' : x.W, LocalCorrespondence.LF.deg w' = 0 → ‖(V.ρ w').det‖ ≤ C := fun w' h' =>
    hC ⟨V.ρ w', ⟨w', h', rfl⟩, rfl⟩
  have h1 : ‖(V.ρ w).det‖ ≤ 1 := le_one_of_pow_bdd fun j => by
    have := hb (w ^ j) (by rw [deg_pow, hw, mul_zero])
    rwa [map_pow, Matrix.det_pow, norm_pow] at this
  have h2 : ‖(V.ρ w⁻¹).det‖ ≤ 1 := le_one_of_pow_bdd fun j => by
    have := hb (w⁻¹ ^ j) (by rw [deg_pow, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_inv, hw, neg_zero, mul_zero])
    rwa [map_pow, Matrix.det_pow, norm_pow] at this
  have h3 : (V.ρ w⁻¹).det * (V.ρ w).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.det_one]
  have h4 : ‖(V.ρ w⁻¹).det‖ * ‖(V.ρ w).det‖ = 1 := by rw [← norm_mul, h3, norm_one]
  nlinarith [norm_nonneg (V.ρ w⁻¹).det, norm_nonneg (V.ρ w).det]

lemma norm_chi_deg (a : LocalCorrespondence.ArtinMapFamily) (χ0 : x.Kˣ →* ℂˣ) (hun : ∀ w : x.W, LocalCorrespondence.LF.deg w = 0 → ‖(χ0 (a x w) : ℂ)‖ = 1)
    (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (w : x.W) :
    ‖(χ0 (a x w) : ℂ)‖ = ‖(χ0 (a x Φ) : ℂ)‖ ^ (-LocalCorrespondence.LF.deg w) := by
  set d := LocalCorrespondence.LF.deg w
  have hw0 : LocalCorrespondence.LF.deg (Φ ^ d * w) = 0 := by
    rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_zpow, hΦ]; ring
  have hw : w = Φ ^ (-d) * (Φ ^ d * w) := by group
  conv_lhs => rw [hw]
  rw [map_mul, map_mul, Units.val_mul, norm_mul, hun _ hw0, mul_one, map_zpow, map_zpow, Units.val_zpow_eq_zpow_val,
    norm_zpow]

lemma unitaryTwist_mul_zpow_eq_mul_normPow (a : LocalCorrespondence.ArtinMapFamily) (hArt : ∀ w : x.W, ‖(a x w : x.K)‖ = (x.q : ℝ) ^ LocalCorrespondence.LF.deg w) (χ0 : x.Kˣ →* ℂˣ)
    (r0 : ℝ) (hr0 : 0 < r0) (hnorm : ∀ w : x.W, ‖(χ0 (a x w) : ℂ)‖ = r0 ^ (-LocalCorrespondence.LF.deg w)) (τ : ℝ) (z : ℂ)
    (hz : ‖z‖ = 1) (w : x.W) :
    ((xiT χ0 τ (a x w) : Circle) : ℂ) * z ^ (-LocalCorrespondence.LF.deg w) = (χ0 (a x w) : ℂ) *
      LocalCorrespondence.LF.nrm (-((Complex.log z - Real.log r0) / Complex.log (x.q : ℂ) - τ * I)) w := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hLq : Complex.log (x.q : ℂ) = ((Real.log (x.q : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
  have hL0 : ((Real.log (x.q : ℝ) : ℝ) : ℂ) ≠ 0 := by rw [← hLq]; exact log_q_ne x
  set d := LocalCorrespondence.LF.deg w
  rw [coe_unitaryTwist, hnorm w, hArt w, Real.log_zpow]
  unfold LocalCorrespondence.LF.nrm
  rw [Complex.cpow_def_of_ne_zero (q_ne_zero' x), hLq]
  have hr : ((r0 ^ (-d) : ℝ) : ℂ) = Complex.exp ((-d : ℤ) * (Real.log r0 : ℂ)) := by
    rw [Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hr0, Complex.ofReal_zpow]
  have hzp : z ^ (-d) = Complex.exp ((-d : ℤ) * Complex.log z) := by
    rw [Complex.exp_int_mul, Complex.exp_log hz0]
  rw [hr, hzp, div_eq_mul_inv, ← Complex.exp_neg, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have hL1 : Complex.log (x.q : ℂ) ≠ 0 := log_q_ne x
  rw [← hLq]
  push_cast
  field_simp
  ring

end ArtinGaloisProofs.LocalFactorComparisonTwist

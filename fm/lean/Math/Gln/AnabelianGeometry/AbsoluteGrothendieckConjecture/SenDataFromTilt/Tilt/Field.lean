import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Tilt.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Tilt.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity

namespace AbsoluteGrothendieck.SenDataFromTilt.T1

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Ideal Filter Topology

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

theorem padicComplex_norm_prime_pos : 0 < ‖(p : ℂ_[p])‖ := by
  rw [padicComplex_norm_prime₄]; exact inv_pos.mpr (by exact_mod_cast hp.out.pos)

theorem padicComplex_norm_prime_lt_one₄ : ‖(p : ℂ_[p])‖ < 1 := by
  rw [padicComplex_norm_prime₄]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

instance fact_not_isUnit_prime_unitBall : Fact ¬IsUnit (p : unitBallSubring ℂ_[p]) :=
  ⟨(unitBallSubring_adic (padicComplex_norm_prime_pos p) (padicComplex_norm_prime_lt_one₄ p)).1⟩

instance isAdicComplete_unitBallSubring_padicComplex : IsAdicComplete (span {(p : unitBallSubring ℂ_[p])}) (unitBallSubring ℂ_[p]) :=
  (unitBallSubring_adic (padicComplex_norm_prime_pos p) (padicComplex_norm_prime_lt_one₄ p)).2

abbrev TiltIntegers : Type := PreTilt (unitBallSubring ℂ_[p]) p

instance TiltIntegers_dom : IsDomain (TiltIntegers p) := isDomain_preTilt_unitBallSubring

def untiltHom : TiltIntegers p →* ℂ_[p] :=
  ((unitBallSubring ℂ_[p]).subtype : unitBallSubring ℂ_[p] →* ℂ_[p]).comp PreTilt.untilt

theorem untiltHom_apply (x : TiltIntegers p) : untiltHom p x = ((x.untilt : unitBallSubring ℂ_[p]) : ℂ_[p]) :=
  rfl

variable {p}

theorem untiltHom_le (x : TiltIntegers p) : ‖untiltHom p x‖ ≤ 1 := (x.untilt).2

theorem untiltHom_zero : untiltHom p 0 = 0 := by
  rw [untiltHom_apply]
  have h0 : (0 : TiltIntegers p).untilt = 0 := Perfection.teichmuller_zero
  rw [h0]; rfl

theorem untiltHom_ne_zero {x : TiltIntegers p} (hx : x ≠ 0) : untiltHom p x ≠ 0 :=
  preTilt_coe_untilt_ne_zero hx

theorem untiltHom_eq_zero {x : TiltIntegers p} : untiltHom p x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => untiltHom_ne_zero hx h, fun h => by rw [h, untiltHom_zero]⟩

theorem unitBallSubring_mk_eq_zero_iff_norm_le (w : unitBallSubring ℂ_[p]) :
    Ideal.Quotient.mk (span {(p : unitBallSubring ℂ_[p])}) w = 0 ↔ ‖(w : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← pow_one (span {(p : unitBallSubring ℂ_[p])}),
    mem_span_pow_iff (norm_pos_iff.mp (padicComplex_norm_prime_pos p)), pow_one]

theorem tiltIntegers_coeff_eq_zero_iff (z : TiltIntegers p) (n : ℕ) :
    PreTilt.coeff n z = 0 ↔ ‖untiltHom p z‖ ≤ ‖(p : ℂ_[p])‖ ^ (p ^ n) := by
  rw [← untiltFrobRoot_mk, unitBallSubring_mk_eq_zero_iff_norm_le, untiltHom_apply, ← untiltFrobRoot_pow n z, Subring.coe_pow,
    norm_pow]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
    (pow_ne_zero _ hp.out.ne_zero)).symm

theorem untiltHom_add_le (x y : TiltIntegers p) :
    ‖untiltHom p (x + y)‖ ≤ max ‖untiltHom p x‖ ‖untiltHom p y‖ := by
  rcases le_total ‖untiltHom p x‖ ‖untiltHom p y‖ with h | h
  · by_cases hy : y = 0
    · rw [hy, add_zero]; exact le_max_left _ _
    obtain ⟨z, rfl⟩ := preTilt_dvd_of_norm_untilt_le₂ hy h
    have : y * z + y = y * (z + 1) := by ring
    rw [this, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (untiltHom_le _)).trans (le_max_right _ _)
  · by_cases hx : x = 0
    · rw [hx, zero_add]; exact le_max_right _ _
    obtain ⟨z, rfl⟩ := preTilt_dvd_of_norm_untilt_le₂ hx h
    have : x + x * z = x * (z + 1) := by ring
    rw [this, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (untiltHom_le _)).trans (le_max_left _ _)

theorem untiltHom_add_sub (x y : TiltIntegers p) :
    ‖untiltHom p (x + y) - untiltHom p x - untiltHom p y‖ ≤ ‖(p : ℂ_[p])‖ := by
  have h : Ideal.Quotient.mk (span {(p : unitBallSubring ℂ_[p])})
      ((x + y).untilt - x.untilt - y.untilt) = 0 := by
    rw [map_sub, map_sub, PreTilt.mk_untilt_eq_coeff_zero, PreTilt.mk_untilt_eq_coeff_zero,
      PreTilt.mk_untilt_eq_coeff_zero, map_add]
    ring
  rw [unitBallSubring_mk_eq_zero_iff_norm_le] at h
  simpa [untiltHom_apply] using h

variable (p)

def TiltField : Type := FractionRing (TiltIntegers p)

instance TiltField_field : Field (TiltField p) := inferInstanceAs (Field (FractionRing (TiltIntegers p)))

instance TiltField_alg : Algebra (TiltIntegers p) (TiltField p) :=
  inferInstanceAs (Algebra (TiltIntegers p) (FractionRing (TiltIntegers p)))

instance TiltField_frac : IsFractionRing (TiltIntegers p) (TiltField p) :=
  inferInstanceAs (IsFractionRing (TiltIntegers p) (FractionRing (TiltIntegers p)))

theorem untiltHom_unit (y : nonZeroDivisors (TiltIntegers p)) : IsUnit (untiltHom p y) :=
  isUnit_iff_ne_zero.mpr (untiltHom_ne_zero (nonZeroDivisors.ne_zero y.2))

def tiltFieldSharp : TiltField p →* ℂ_[p] :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors (TiltIntegers p)) (TiltField p)).lift
    (untiltHom_unit p)

abbrev tiltIntegersInclusion : TiltIntegers p →+* TiltField p := algebraMap (TiltIntegers p) (TiltField p)

variable {p}

theorem tiltFieldSharp_alg (x : TiltIntegers p) : tiltFieldSharp p (tiltIntegersInclusion p x) = untiltHom p x :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors (TiltIntegers p)) (TiltField p)).lift_eq
    (untiltHom_unit p) x

theorem tiltIntegersInclusion_inj : Function.Injective (tiltIntegersInclusion p) := IsFractionRing.injective _ _

theorem tiltIntegersInclusion_ne_zero {x : TiltIntegers p} (hx : x ≠ 0) : tiltIntegersInclusion p x ≠ 0 :=
  fun h => hx (tiltIntegersInclusion_inj (h.trans (map_zero _).symm))

theorem tiltFieldSharp_zero : tiltFieldSharp p 0 = 0 := by
  rw [← map_zero (tiltIntegersInclusion p), tiltFieldSharp_alg, untiltHom_zero]

theorem tiltFieldSharp_div (a s : TiltIntegers p) (hs : s ≠ 0) :
    tiltFieldSharp p (tiltIntegersInclusion p a / tiltIntegersInclusion p s) = untiltHom p a / untiltHom p s := by
  have h : tiltIntegersInclusion p a / tiltIntegersInclusion p s * tiltIntegersInclusion p s = tiltIntegersInclusion p a :=
    div_mul_cancel₀ _ (tiltIntegersInclusion_ne_zero hs)
  have h2 := congrArg (tiltFieldSharp p) h
  rw [map_mul, tiltFieldSharp_alg, tiltFieldSharp_alg] at h2
  exact eq_div_of_mul_eq (untiltHom_ne_zero hs) h2

theorem tiltField_exists_eq_div (x : TiltField p) : ∃ a s : TiltIntegers p, s ≠ 0 ∧ x = tiltIntegersInclusion p a / tiltIntegersInclusion p s := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := TiltIntegers p) x
  exact ⟨a, s, nonZeroDivisors.ne_zero hs, rfl⟩

theorem tiltFieldSharp_ne_zero {x : TiltField p} (hx : x ≠ 0) : tiltFieldSharp p x ≠ 0 := by
  obtain ⟨a, s, hs, rfl⟩ := tiltField_exists_eq_div x
  rw [tiltFieldSharp_div a s hs]
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  exact div_ne_zero (untiltHom_ne_zero ha) (untiltHom_ne_zero hs)

theorem tiltFieldSharp_eq_zero {x : TiltField p} : tiltFieldSharp p x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => tiltFieldSharp_ne_zero hx h, fun h => by rw [h, tiltFieldSharp_zero]⟩

theorem tiltFieldSharp_inv (x : TiltField p) : tiltFieldSharp p x⁻¹ = (tiltFieldSharp p x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, tiltFieldSharp_zero, inv_zero]
  have h := congrArg (tiltFieldSharp p) (mul_inv_cancel₀ hx)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem exists_tiltIntegers_of_norm_tiltFieldSharp_le_one {x : TiltField p} (hx : ‖tiltFieldSharp p x‖ ≤ 1) : ∃ a, x = tiltIntegersInclusion p a := by
  obtain ⟨a, s, hs, rfl⟩ := tiltField_exists_eq_div x
  rw [tiltFieldSharp_div a s hs, norm_div] at hx
  have hs' : 0 < ‖untiltHom p s‖ := norm_pos_iff.mpr (untiltHom_ne_zero hs)
  obtain ⟨z, rfl⟩ := preTilt_dvd_of_norm_untilt_le₂ hs ((div_le_one hs').mp hx)
  refine ⟨z, ?_⟩
  rw [map_mul, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (tiltIntegersInclusion_ne_zero hs)]

theorem tiltFieldSharp_add_one (z : TiltField p) : ‖tiltFieldSharp p (z + 1)‖ ≤ max ‖tiltFieldSharp p z‖ 1 := by
  rcases le_or_gt ‖tiltFieldSharp p z‖ 1 with h | h
  · obtain ⟨a, rfl⟩ := exists_tiltIntegers_of_norm_tiltFieldSharp_le_one h
    rw [← map_one (tiltIntegersInclusion p), ← map_add, tiltFieldSharp_alg, tiltFieldSharp_alg]
    refine (untiltHom_add_le a 1).trans ?_
    rw [map_one, norm_one]
  · have hz : z ≠ 0 := by rintro rfl; rw [tiltFieldSharp_zero, norm_zero] at h; linarith
    have hi : ‖tiltFieldSharp p z⁻¹‖ ≤ 1 := by
      rw [tiltFieldSharp_inv, norm_inv]; exact inv_le_one_of_one_le₀ h.le
    obtain ⟨c, hc⟩ := exists_tiltIntegers_of_norm_tiltFieldSharp_le_one hi
    have : z + 1 = z * tiltIntegersInclusion p (1 + c) := by
      rw [map_add, map_one, ← hc, mul_add, mul_one, mul_inv_cancel₀ hz, add_comm]
    rw [this, map_mul, norm_mul, tiltFieldSharp_alg]
    exact (mul_le_of_le_one_right (norm_nonneg _) (untiltHom_le _)).trans (le_max_left _ _)

theorem tiltFieldSharp_add_le (x y : TiltField p) :
    ‖tiltFieldSharp p (x + y)‖ ≤ max ‖tiltFieldSharp p x‖ ‖tiltFieldSharp p y‖ := by
  by_cases hy : y = 0
  · rw [hy, add_zero]; exact le_max_left _ _
  have h : x + y = y * (x / y + 1) := by field_simp
  have hxy : ‖tiltFieldSharp p (x / y)‖ = ‖tiltFieldSharp p x‖ / ‖tiltFieldSharp p y‖ := by
    rw [div_eq_mul_inv, map_mul, tiltFieldSharp_inv, norm_mul, norm_inv, div_eq_mul_inv]
  have hy0 : 0 < ‖tiltFieldSharp p y‖ := norm_pos_iff.mpr (tiltFieldSharp_ne_zero hy)
  rw [h, map_mul, norm_mul]
  calc ‖tiltFieldSharp p y‖ * ‖tiltFieldSharp p (x / y + 1)‖
      ≤ ‖tiltFieldSharp p y‖ * max ‖tiltFieldSharp p (x / y)‖ 1 :=
        mul_le_mul_of_nonneg_left (tiltFieldSharp_add_one _) hy0.le
    _ = max ‖tiltFieldSharp p x‖ ‖tiltFieldSharp p y‖ := by
        rw [mul_max_of_nonneg _ _ hy0.le, hxy, mul_div_cancel₀ _ hy0.ne', mul_one, max_comm]

variable (p)

def tiltAbsoluteValue : AbsoluteValue (TiltField p) ℝ where
  toFun x := ‖tiltFieldSharp p x‖
  map_mul' x y := by simp only [map_mul, norm_mul]
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp only [norm_eq_zero, tiltFieldSharp_eq_zero]
  add_le' x y := (tiltFieldSharp_add_le x y).trans (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

end

end AbsoluteGrothendieck.SenDataFromTilt.T1

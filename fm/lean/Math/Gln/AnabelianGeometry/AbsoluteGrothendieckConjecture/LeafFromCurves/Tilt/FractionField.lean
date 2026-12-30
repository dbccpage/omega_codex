import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.Tilt.Untilt

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 Ideal Filter Topology

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [hK : Fact (‖(p : K)‖ = (p : ℝ)⁻¹)]

def tiltFractionField₂ : Type := FractionRing (unitBallPreTilt p K)

instance instFieldTiltFractionField : Field (tiltFractionField₂ p K) := inferInstanceAs (Field (FractionRing (unitBallPreTilt p K)))

instance instAlgebraTiltFractionField : Algebra (unitBallPreTilt p K) (tiltFractionField₂ p K) :=
  inferInstanceAs (Algebra (unitBallPreTilt p K) (FractionRing (unitBallPreTilt p K)))

instance instIsFractionRingTiltFractionField : IsFractionRing (unitBallPreTilt p K) (tiltFractionField₂ p K) :=
  inferInstanceAs (IsFractionRing (unitBallPreTilt p K) (FractionRing (unitBallPreTilt p K)))

theorem isUnit_untiltToField_of_nonZeroDivisors (y : nonZeroDivisors (unitBallPreTilt p K)) : IsUnit (untiltToField p K y) :=
  isUnit_iff_ne_zero.mpr (s0_ne_zero (nonZeroDivisors.ne_zero y.2))

def tiltSharp : tiltFractionField₂ p K →* K :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors (unitBallPreTilt p K)) (tiltFractionField₂ p K)).lift
    (isUnit_untiltToField_of_nonZeroDivisors p K)

abbrev preTiltInclusion : unitBallPreTilt p K →+* tiltFractionField₂ p K := algebraMap (unitBallPreTilt p K) (tiltFractionField₂ p K)

variable {p K}

theorem tiltSharp_preTiltInclusion (x : unitBallPreTilt p K) : tiltSharp p K (preTiltInclusion p K x) = untiltToField p K x :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors (unitBallPreTilt p K)) (tiltFractionField₂ p K)).lift_eq
    (isUnit_untiltToField_of_nonZeroDivisors p K) x

theorem preTiltInclusion_injective : Function.Injective (preTiltInclusion p K) := IsFractionRing.injective _ _

theorem preTiltInclusion_ne_zero {x : unitBallPreTilt p K} (hx : x ≠ 0) : preTiltInclusion p K x ≠ 0 :=
  fun h => hx (preTiltInclusion_injective (h.trans (map_zero _).symm))

theorem tiltSharp_zero : tiltSharp p K 0 = 0 := by
  rw [← map_zero (preTiltInclusion p K), tiltSharp_preTiltInclusion, s0_zero]

theorem tiltSharp_div (a s : unitBallPreTilt p K) (hs : s ≠ 0) :
    tiltSharp p K (preTiltInclusion p K a / preTiltInclusion p K s) = untiltToField p K a / untiltToField p K s := by
  have h : preTiltInclusion p K a / preTiltInclusion p K s * preTiltInclusion p K s = preTiltInclusion p K a :=
    div_mul_cancel₀ _ (preTiltInclusion_ne_zero hs)
  have h2 := congrArg (tiltSharp p K) h
  rw [map_mul, tiltSharp_preTiltInclusion, tiltSharp_preTiltInclusion] at h2
  exact eq_div_of_mul_eq (s0_ne_zero hs) h2

theorem exists_eq_preTiltInclusion_div (x : tiltFractionField₂ p K) : ∃ a s : unitBallPreTilt p K, s ≠ 0 ∧ x = preTiltInclusion p K a / preTiltInclusion p K s := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := unitBallPreTilt p K) x
  exact ⟨a, s, nonZeroDivisors.ne_zero hs, rfl⟩

theorem sh_ne_zero {x : tiltFractionField₂ p K} (hx : x ≠ 0) : tiltSharp p K x ≠ 0 := by
  obtain ⟨a, s, hs, rfl⟩ := exists_eq_preTiltInclusion_div x
  rw [tiltSharp_div a s hs]
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  exact div_ne_zero (s0_ne_zero ha) (s0_ne_zero hs)

theorem tiltSharp_eq_zero_iff {x : tiltFractionField₂ p K} : tiltSharp p K x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => sh_ne_zero hx h, fun h => by rw [h, tiltSharp_zero]⟩

theorem tiltSharp_inv (x : tiltFractionField₂ p K) : tiltSharp p K x⁻¹ = (tiltSharp p K x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, tiltSharp_zero, inv_zero]
  have h := congrArg (tiltSharp p K) (mul_inv_cancel₀ hx)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem exists_preTiltInclusion_of_norm_tiltSharp_le_one {x : tiltFractionField₂ p K} (hx : ‖tiltSharp p K x‖ ≤ 1) : ∃ a, x = preTiltInclusion p K a := by
  obtain ⟨a, s, hs, rfl⟩ := exists_eq_preTiltInclusion_div x
  rw [tiltSharp_div a s hs, norm_div] at hx
  have hs' : 0 < ‖untiltToField p K s‖ := norm_pos_iff.mpr (s0_ne_zero hs)
  obtain ⟨z, rfl⟩ := af1_dvd_of_norm_le hs ((div_le_one hs').mp hx)
  refine ⟨z, ?_⟩
  rw [map_mul, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (preTiltInclusion_ne_zero hs)]

theorem sh_add_one (z : tiltFractionField₂ p K) : ‖tiltSharp p K (z + 1)‖ ≤ max ‖tiltSharp p K z‖ 1 := by
  rcases le_or_gt ‖tiltSharp p K z‖ 1 with h | h
  · obtain ⟨a, rfl⟩ := exists_preTiltInclusion_of_norm_tiltSharp_le_one h
    rw [← map_one (preTiltInclusion p K), ← map_add, tiltSharp_preTiltInclusion, tiltSharp_preTiltInclusion]
    refine (s0_add_le a 1).trans ?_
    rw [map_one, norm_one]
  · have hz : z ≠ 0 := by rintro rfl; rw [tiltSharp_zero, norm_zero] at h; linarith
    have hi : ‖tiltSharp p K z⁻¹‖ ≤ 1 := by
      rw [tiltSharp_inv, norm_inv]; exact inv_le_one_of_one_le₀ h.le
    obtain ⟨c, hc⟩ := exists_preTiltInclusion_of_norm_tiltSharp_le_one hi
    have : z + 1 = z * preTiltInclusion p K (1 + c) := by
      rw [map_add, map_one, ← hc, mul_add, mul_one, mul_inv_cancel₀ hz, add_comm]
    rw [this, map_mul, norm_mul, tiltSharp_preTiltInclusion]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_untiltToField_le_one _)).trans (le_max_left _ _)

theorem sh_add_le (x y : tiltFractionField₂ p K) :
    ‖tiltSharp p K (x + y)‖ ≤ max ‖tiltSharp p K x‖ ‖tiltSharp p K y‖ := by
  by_cases hy : y = 0
  · rw [hy, add_zero]; exact le_max_left _ _
  have h : x + y = y * (x / y + 1) := by field_simp
  have hxy : ‖tiltSharp p K (x / y)‖ = ‖tiltSharp p K x‖ / ‖tiltSharp p K y‖ := by
    rw [div_eq_mul_inv, map_mul, tiltSharp_inv, norm_mul, norm_inv, div_eq_mul_inv]
  have hy0 : 0 < ‖tiltSharp p K y‖ := norm_pos_iff.mpr (sh_ne_zero hy)
  rw [h, map_mul, norm_mul]
  calc ‖tiltSharp p K y‖ * ‖tiltSharp p K (x / y + 1)‖
      ≤ ‖tiltSharp p K y‖ * max ‖tiltSharp p K (x / y)‖ 1 :=
        mul_le_mul_of_nonneg_left (sh_add_one _) hy0.le
    _ = max ‖tiltSharp p K x‖ ‖tiltSharp p K y‖ := by
        rw [mul_max_of_nonneg _ _ hy0.le, hxy, mul_div_cancel₀ _ hy0.ne', mul_one, max_comm]

variable (p K)

def tiltAbsoluteValue₂ : AbsoluteValue (tiltFractionField₂ p K) ℝ where
  toFun x := ‖tiltSharp p K x‖
  map_mul' x y := by simp only [map_mul, norm_mul]
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp only [norm_eq_zero, tiltSharp_eq_zero_iff]
  add_le' x y := (sh_add_le x y).trans (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

end

end AbsoluteGrothendieck.TiltCurvesLeaf

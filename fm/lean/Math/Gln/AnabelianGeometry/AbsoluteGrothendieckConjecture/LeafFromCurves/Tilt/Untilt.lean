import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.RootSystemTilts

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 Ideal Filter Topology

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [hK : Fact (‖(p : K)‖ = (p : ℝ)⁻¹)]

theorem norm_prime_pos_untilt : 0 < ‖(p : K)‖ := by
  rw [hK.out]; exact inv_pos.mpr (by exact_mod_cast hp.out.pos)

theorem norm_prime_lt_one_untilt : ‖(p : K)‖ < 1 := by
  rw [hK.out]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

instance factNotIsUnitPClosedUnitBall : Fact ¬IsUnit (p : ultrametricClosedUnitBallSubring K) :=
  ⟨(ultrametricClosedUnitBallSubring_adic (norm_prime_pos_untilt p K) (norm_prime_lt_one_untilt p K)).1⟩

instance instIsAdicCompleteClosedUnitBall : IsAdicComplete (span {(p : ultrametricClosedUnitBallSubring K)}) (ultrametricClosedUnitBallSubring K) :=
  (ultrametricClosedUnitBallSubring_adic (norm_prime_pos_untilt p K) (norm_prime_lt_one_untilt p K)).2

abbrev unitBallPreTilt : Type := PreTilt (ultrametricClosedUnitBallSubring K) p

instance instIsDomainUnitBallPreTilt : IsDomain (unitBallPreTilt p K) := af1_isDomain_tilt

def untiltToField : unitBallPreTilt p K →* K :=
  ((ultrametricClosedUnitBallSubring K).subtype : ultrametricClosedUnitBallSubring K →* K).comp PreTilt.untilt

theorem untiltToField_apply (x : unitBallPreTilt p K) : untiltToField p K x = ((x.untilt : ultrametricClosedUnitBallSubring K) : K) :=
  rfl

variable {p K}

theorem norm_untiltToField_le_one (x : unitBallPreTilt p K) : ‖untiltToField p K x‖ ≤ 1 := (x.untilt).2

theorem s0_zero : untiltToField p K 0 = 0 := by
  rw [untiltToField_apply]
  have h0 : (0 : unitBallPreTilt p K).untilt = 0 := Perfection.teichmuller_zero
  rw [h0]; rfl

theorem s0_ne_zero {x : unitBallPreTilt p K} (hx : x ≠ 0) : untiltToField p K x ≠ 0 :=
  af1_untilt_ne_zero hx

theorem s0_eq_zero {x : unitBallPreTilt p K} : untiltToField p K x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => s0_ne_zero hx h, fun h => by rw [h, s0_zero]⟩

theorem mk_span_prime_eq_zero_iff_norm_le (w : ultrametricClosedUnitBallSubring K) :
    Ideal.Quotient.mk (span {(p : ultrametricClosedUnitBallSubring K)}) w = 0 ↔ ‖(w : K)‖ ≤ ‖(p : K)‖ := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← pow_one (span {(p : ultrametricClosedUnitBallSubring K)}),
    af1_mem_span_pow_iff (norm_pos_iff.mp (norm_prime_pos_untilt p K)), pow_one]

theorem preTilt_coeff_eq_zero_iff_norm_untilt_le (z : unitBallPreTilt p K) (n : ℕ) :
    PreTilt.coeff n z = 0 ↔ ‖untiltToField p K z‖ ≤ ‖(p : K)‖ ^ (p ^ n) := by
  rw [← af1_r_mk, mk_span_prime_eq_zero_iff_norm_le, untiltToField_apply, ← af1_r_pow n z, Subring.coe_pow,
    norm_pow]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
    (pow_ne_zero _ hp.out.ne_zero)).symm

theorem s0_add_le (x y : unitBallPreTilt p K) :
    ‖untiltToField p K (x + y)‖ ≤ max ‖untiltToField p K x‖ ‖untiltToField p K y‖ := by
  rcases le_total ‖untiltToField p K x‖ ‖untiltToField p K y‖ with h | h
  · by_cases hy : y = 0
    · rw [hy, add_zero]; exact le_max_left _ _
    obtain ⟨z, rfl⟩ := af1_dvd_of_norm_le hy h
    have : y * z + y = y * (z + 1) := by ring
    rw [this, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_untiltToField_le_one _)).trans (le_max_right _ _)
  · by_cases hx : x = 0
    · rw [hx, zero_add]; exact le_max_right _ _
    obtain ⟨z, rfl⟩ := af1_dvd_of_norm_le hx h
    have : x + x * z = x * (z + 1) := by ring
    rw [this, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_untiltToField_le_one _)).trans (le_max_left _ _)

theorem s0_add_sub (x y : unitBallPreTilt p K) :
    ‖untiltToField p K (x + y) - untiltToField p K x - untiltToField p K y‖ ≤ ‖(p : K)‖ := by
  have h : Ideal.Quotient.mk (span {(p : ultrametricClosedUnitBallSubring K)})
      ((x + y).untilt - x.untilt - y.untilt) = 0 := by
    rw [map_sub, map_sub, PreTilt.mk_untilt_eq_coeff_zero, PreTilt.mk_untilt_eq_coeff_zero,
      PreTilt.mk_untilt_eq_coeff_zero, map_add]
    ring
  rw [mk_span_prime_eq_zero_iff_norm_le] at h
  simpa [untiltToField_apply] using h

end

end AbsoluteGrothendieck.TiltCurvesLeaf

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.MaximalIdealPowers

open scoped MvPowerSeries.WithPiTopology

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.I
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.CoefficientRings MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def powerSeriesCharacter (b : Fin h → ℤ_[p]) : MvPowerSeries (Fin h) ℤ_[p] := universalPadicCharacter p h (Multiplicative.ofAdd b)

theorem powerSeriesCharacter_add (a b : Fin h → ℤ_[p]) : powerSeriesCharacter (a + b) = powerSeriesCharacter a * powerSeriesCharacter b := by
  rw [powerSeriesCharacter, ofAdd_add, map_mul]; rfl

theorem powerSeriesCharacter_zero : powerSeriesCharacter (0 : Fin h → ℤ_[p]) = 1 := by
  rw [powerSeriesCharacter, ofAdd_zero, map_one]

theorem constantCoeff_powerSeriesCharacter (b : Fin h → ℤ_[p]) : constantCoeff (powerSeriesCharacter b) = 1 := kap0_cc p h _

theorem continuous_powerSeriesCharacter : Continuous (powerSeriesCharacter : (Fin h → ℤ_[p]) → _) := (kap0_cont p h).comp continuous_ofAdd

theorem coeff_single_one_mul₄ (i : Fin h) (f g : MvPowerSeries (Fin h) ℤ_[p]) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g + coeff (Finsupp.single i 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem coeff_single_powerSeriesCharacter (i : Fin h) (b : Fin h → ℤ_[p]) : coeff (Finsupp.single i 1) (powerSeriesCharacter b) = b i := by
  classical
  let f : (Fin h → ℤ_[p]) →+ ℤ_[p] := AddMonoidHom.mk' (fun b => coeff (Finsupp.single i 1) (powerSeriesCharacter b)) fun a b => by
    rw [powerSeriesCharacter_add, coeff_single_one_mul₄, constantCoeff_powerSeriesCharacter, constantCoeff_powerSeriesCharacter]; ring
  have hf : Continuous f := (WithPiTopology.continuous_coeff ℤ_[p] _).comp continuous_powerSeriesCharacter
  have hs : ∀ (b0 : Fin h → ℤ_[p]) (c : ℤ_[p]), f (c • b0) = c * f b0 := fun b0 c =>
    congrFun ((PadicInt.denseRange_natCast (p := p)).equalizer (g := fun c : ℤ_[p] => f (c • b0))
      (h := fun c : ℤ_[p] => c * f b0) (hf.comp (continuous_id.smul continuous_const))
      (continuous_id.mul continuous_const) (funext fun n => by
        show f ((n : ℤ_[p]) • b0) = (n : ℤ_[p]) * f b0
        rw [Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul])) c
  have h1 : ∀ j, f (Pi.single j 1) = if i = j then 1 else 0 := fun j => by
    show coeff (Finsupp.single i 1) (universalPadicCharacter p h _) = _
    rw [kap0_X, map_add, coeff_one, coeff_X]
    simp [Finsupp.single_left_inj]
  show f b = b i
  have e : b = ∑ j, b j • (Pi.single j 1 : Fin h → ℤ_[p]) := by
    funext k; simp [Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, hs, h1]

theorem powerSeriesCharacter_ne_one {b : Fin h → ℤ_[p]} (hb : b ≠ 0) : powerSeriesCharacter b ≠ 1 := fun e => hb (funext fun i => by
  classical
  rw [← coeff_single_powerSeriesCharacter i b, e, coeff_one]; simp)

theorem mem_maximalIdeal_of_dvd_constantCoeff {f : MvPowerSeries (Fin h) ℤ_[p]} (hf : (p : ℤ_[p]) ∣ constantCoeff f) : f ∈ padicSeriesMaximalIdeal p h := by
  rw [← pow_one (padicSeriesMaximalIdeal p h), mem_maximalIdeal_pow_iff_dvd_coeff₂]
  intro M
  by_cases hM : M = 0
  · simpa [hM] using hf
  · have : M.degree ≠ 0 := fun e => hM ((Finsupp.degree_eq_zero_iff M).1 e)
    rw [show 1 - M.degree = 0 by omega]
    simp

theorem powerSeriesCharacter_pow_smul_sub_one_mem (k : ℕ) (b : Fin h → ℤ_[p]) : powerSeriesCharacter ((p : ℤ_[p]) ^ k • b) - 1 ∈ padicSeriesMaximalIdeal p h ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : powerSeriesCharacter ((p : ℤ_[p]) ^ (k + 1) • b) = powerSeriesCharacter ((p : ℤ_[p]) ^ k • b) ^ p := by
      rw [pow_succ', mul_smul, Nat.cast_smul_eq_nsmul, powerSeriesCharacter, ofAdd_nsmul, map_pow]; rfl
    rw [e, ← mul_geom_sum, pow_succ]
    refine Ideal.mul_mem_mul ih (mem_maximalIdeal_of_dvd_constantCoeff ?_)
    simp [map_sum, constantCoeff_powerSeriesCharacter]

theorem isClosed_maximalIdeal_pow (k : ℕ) : IsClosed ((padicSeriesMaximalIdeal p h ^ k : Ideal _) : Set (MvPowerSeries (Fin h) ℤ_[p])) := by
  have e : ((padicSeriesMaximalIdeal p h ^ k : Ideal _) : Set (MvPowerSeries (Fin h) ℤ_[p])) =
      ⋂ M : Fin h →₀ ℕ, {f | ‖coeff M f‖ ≤ (p : ℝ) ^ (-((k - M.degree : ℕ) : ℤ))} := by
    ext f
    simp only [SetLike.mem_coe, mem_maximalIdeal_pow_iff_dvd_coeff₂, Set.mem_iInter, Set.mem_setOf_eq,
      PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  rw [e]
  exact isClosed_iInter fun M => isClosed_le (WithPiTopology.continuous_coeff ℤ_[p] M).norm continuous_const

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.I

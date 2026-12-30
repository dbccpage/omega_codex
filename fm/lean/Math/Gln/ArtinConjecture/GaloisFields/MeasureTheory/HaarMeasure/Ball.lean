import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.SupportAndVolumes
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SphericalIndicator
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.HaarMeasureBall
open LocalCorrespondence LocalCorrespondence.LF

theorem ball_top {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) : D.dx {a : x.K | ‖a‖ ≤ 1} ≠ ⊤ := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have : BorelSpace x.K := ⟨rfl⟩
  have e : {a : x.K | ‖a‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext a
    simp
  rw [e]
  exact (isCompact_closedBall _ _).measure_lt_top.ne

end ArtinGaloisProofs.HaarMeasureBall

theorem ArtinGalois.EllipticWhittakerLocal.haarBall_holds : ArtinGalois.EllipticWhittakerLocal.HaarBall := by
  unfold ArtinGalois.EllipticWhittakerLocal.HaarBall ArtinGalois.EllipticWhittakerLocal.HaarBallSt
  intro x D
  have : D.dx.IsAddHaarMeasure := D.haar
  have hq : 1 < (x.q : ℝ) := ArtinGaloisProofs.SplitUnramifiedVector.q1 x
  set c : ℝ := (D.dx {a : x.K | ‖a‖ ≤ 1}).toReal
  refine ⟨(x.q : ℝ) * max 1 c, fun j => ?_⟩
  have hb : D.dx {a : x.K | ‖a‖ ≤ (x.q : ℝ) ^ (j : ℤ)} =
      ENNReal.ofReal ((x.q : ℝ) ^ (j : ℤ)) * D.dx {a : x.K | ‖a‖ ≤ 1} :=
    ArtinGaloisProofs.SplitUnramifiedVector.hball D.dx j
  rw [zpow_natCast] at hb
  have h0 : D.dx {a : x.K | ‖a‖ ≤ 1} = ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal (ArtinGaloisProofs.HaarMeasureBall.ball_top D)).symm
  rw [hb, h0, ← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hq.le) j), mul_pow]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_right₀ hq.le j.le_succ) ?_ ENNReal.toReal_nonneg
    (pow_nonneg (zero_le_one.trans hq.le) _))
  exact (le_max_right 1 c).trans (le_self_pow₀ (le_max_left 1 c) j.succ_ne_zero)

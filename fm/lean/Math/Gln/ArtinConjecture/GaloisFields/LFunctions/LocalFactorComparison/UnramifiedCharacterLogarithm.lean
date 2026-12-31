import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.TwistedFunctionalEquation
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.VerticalShift
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.HeckeApproximation
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par NumberField Filter
open LocalCorrespondence (lf WD)
open scoped Classical

lemma log_q_pos (x : LocalCorrespondence.LF) : 0 < Real.log (x.q : ℝ) :=
  Real.log_pos (by exact_mod_cast ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt x)

lemma log_q_ne (x : LocalCorrespondence.LF) : Complex.log (x.q : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  exact_mod_cast (log_q_pos x).ne'

lemma zpow_nrm {x : LocalCorrespondence.LF} (z : ℂ) (hz : z ≠ 0) (w : x.W) :
    z ^ (-LocalCorrespondence.LF.deg w) = LocalCorrespondence.LF.nrm (-(Complex.log z / Complex.log (x.q : ℂ))) w := by
  unfold LocalCorrespondence.LF.nrm
  rw [Complex.cpow_def_of_ne_zero (q_ne_zero' x)]
  have e : Complex.log (x.q : ℂ) * ((LocalCorrespondence.LF.deg w : ℂ) * -(Complex.log z / Complex.log (x.q : ℂ))) =
      ((-LocalCorrespondence.LF.deg w : ℤ) : ℂ) * Complex.log z := by
    field_simp [log_q_ne x]
    push_cast; ring
  rw [e, Complex.exp_int_mul, Complex.exp_log hz]

lemma log_small (δ' : ℝ) (hδ' : 0 < δ') : ∃ δ > 0, ∀ z : ℂ, ‖z - 1‖ < δ → ∀ x : LocalCorrespondence.LF,
    ‖Complex.log z / Complex.log (x.q : ℂ)‖ < δ' := by
  have hc : ContinuousAt Complex.log 1 := continuousAt_clog (by simp [Complex.slitPlane])
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hc (δ' * Real.log 2) (mul_pos hδ' h2)
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun z hz x => ?_⟩
  have hlz : ‖Complex.log z‖ < δ' * Real.log 2 := by
    have := hb (lt_of_lt_of_le (by rw [dist_eq_norm]; exact hz) (min_le_left _ _))
    simpa [dist_eq_norm] using this
  have hq : Real.log 2 ≤ ‖Complex.log (x.q : ℂ)‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (log_q_pos x)]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt x)
  rw [norm_div, div_lt_iff₀ (h2.trans_le hq)]
  calc ‖Complex.log z‖ < δ' * Real.log 2 := hlz
    _ ≤ δ' * ‖Complex.log (x.q : ℂ)‖ := by gcongr

end ArtinGaloisProofs.LocalFactorComparisonTwist

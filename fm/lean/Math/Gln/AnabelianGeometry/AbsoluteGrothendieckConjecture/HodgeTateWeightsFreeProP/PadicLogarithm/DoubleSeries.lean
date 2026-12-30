import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Convergence

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

open Finset

variable {p : ℕ} [Fact p.Prime]

def logOneAddDoubleTerm (p : ℕ) [Fact p.Prime] (w b : ℂ_[p]) (q : ℕ × ℕ) : ℂ_[p] :=
  logOneAddCoeff p (q.1 + q.2) * (w ^ q.1 * b ^ q.2 * (((q.1 + q.2).choose q.1 : ℕ) : ℂ_[p]))

theorem logOneAddDoubleTerm_norm (w b : ℂ_[p]) (R : ℝ) (hw : ‖w‖ ≤ R) (hb : ‖b‖ ≤ R) (q : ℕ × ℕ) :
    ‖logOneAddDoubleTerm p w b q‖ ≤ (((q.1 : ℝ) + 1) * R ^ q.1) * (((q.2 : ℝ) + 1) * R ^ q.2) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hw
  unfold logOneAddDoubleTerm
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 := norm_logOneAddCoeff_le (p := p) (q.1 + q.2)
  have h2 : ‖(((q.1 + q.2).choose q.1 : ℕ) : ℂ_[p])‖ ≤ 1 :=
    IsUltrametricDist.norm_natCast_le_one ℂ_[p] _
  have h3 : ‖w‖ ^ q.1 ≤ R ^ q.1 := pow_le_pow_left₀ (norm_nonneg _) hw _
  have h4 : ‖b‖ ^ q.2 ≤ R ^ q.2 := pow_le_pow_left₀ (norm_nonneg _) hb _
  push_cast at h1
  have a1 : (0 : ℝ) ≤ q.1 := Nat.cast_nonneg _
  have a2 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
  have hq1 : 0 ≤ R ^ q.1 := pow_nonneg hR _
  have hq2 : 0 ≤ R ^ q.2 := pow_nonneg hR _
  have e1 : ‖w‖ ^ q.1 * ‖b‖ ^ q.2 * ‖(((q.1 + q.2).choose q.1 : ℕ) : ℂ_[p])‖ ≤
      R ^ q.1 * R ^ q.2 := by
    calc ‖w‖ ^ q.1 * ‖b‖ ^ q.2 * ‖(((q.1 + q.2).choose q.1 : ℕ) : ℂ_[p])‖
        ≤ ‖w‖ ^ q.1 * ‖b‖ ^ q.2 * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ R ^ q.1 * R ^ q.2 := by
          rw [mul_one]
          exact mul_le_mul h3 h4 (by positivity) hq1
  have hX : 0 ≤ R ^ q.1 * R ^ q.2 := mul_nonneg hq1 hq2
  calc ‖logOneAddCoeff p (q.1 + q.2)‖ *
        (‖w‖ ^ q.1 * ‖b‖ ^ q.2 * ‖(((q.1 + q.2).choose q.1 : ℕ) : ℂ_[p])‖)
      ≤ ((q.1 : ℝ) + q.2) * (R ^ q.1 * R ^ q.2) :=
        mul_le_mul h1 e1 (by positivity) (by positivity)
    _ ≤ (((q.1 : ℝ) + 1) * R ^ q.1) * (((q.2 : ℝ) + 1) * R ^ q.2) := by
        have : (((q.1 : ℝ) + 1) * R ^ q.1) * (((q.2 : ℝ) + 1) * R ^ q.2) -
            ((q.1 : ℝ) + q.2) * (R ^ q.1 * R ^ q.2) =
            ((q.1 : ℝ) * q.2 + 1) * (R ^ q.1 * R ^ q.2) := by ring
        have h5 : 0 ≤ ((q.1 : ℝ) * q.2 + 1) * (R ^ q.1 * R ^ q.2) :=
          mul_nonneg (by positivity) hX
        linarith

theorem logOneAddDoubleTerm_summable (w b : ℂ_[p]) (R : ℝ) (hR1 : R < 1) (hw : ‖w‖ ≤ R)
    (hb : ‖b‖ ≤ R) : Summable (logOneAddDoubleTerm p w b) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hw
  have hg : Summable (fun n : ℕ => ((n : ℝ) + 1) * R ^ n) := by
    have := (summable_natCast_mul_geometric hR hR1).add (summable_geometric_of_lt_one hR hR1)
    convert this using 1
    funext n
    ring
  have hgg := hg.mul_of_nonneg hg (fun n => by dsimp; positivity) (fun n => by dsimp; positivity)
  exact Summable.of_norm_bounded hgg (logOneAddDoubleTerm_norm w b R hw hb)

theorem logOneAddDoubleTerm_antidiag (w b : ℂ_[p]) (k : ℕ) :
    ∑ q ∈ antidiagonal k, logOneAddDoubleTerm p w b q = logOneAddCoeff p k * (w + b) ^ k := by
  rw [(Commute.all w b).add_pow', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  unfold logOneAddDoubleTerm
  rw [hq, nsmul_eq_mul]
  ring

theorem tsum_antidiag {F : ℕ × ℕ → ℂ_[p]} (hF : Summable F) :
    ∑' q, F q = ∑' k, ∑ q ∈ antidiagonal k, F q := by
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq F]
  have hs : Summable (fun c : (Σ n : ℕ, antidiagonal n) =>
      F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd c)) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff (f := F)).mpr hF
  rw [hs.tsum_sigma]
  congr 1
  funext k
  rw [tsum_fintype, ← Finset.sum_coe_sort (antidiagonal k)]
  rfl

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights

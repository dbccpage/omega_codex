import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.EvaluationHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.LogarithmCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative

namespace AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem level_points_finite (h k : ℕ) : (Lev p h k).Finite := by
  classical
  have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  refine (Set.Finite.pi (t := fun _ : Fin h => {x : ℂ_[p] | x ^ p ^ k = 1}) fun _ => ?_).subset ?_
  · refine ((Polynomial.nthRoots (p ^ k) (1 : ℂ_[p])).toFinset.finite_toSet).subset fun x hx => ?_
    simpa [Polynomial.mem_nthRoots hp] using hx
  · intro ζ hζ
    exact Set.mem_univ_pi.2 fun i => hζ i

theorem lev_tor {h k : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : ζ ∈ Lev p h k) : Tor p ζ := ⟨k, hζ⟩

theorem ncard_zeros_level_mul_pow_le {h : ℕ} (D : padicIntMvPowerSeries p h) (hD : D ≠ 0) : ∃ N : ℕ, ∀ k : ℕ,
    Set.ncard {ζ | ζ ∈ Lev p h k ∧ ev p ζ D = 0} * p ^ k ≤ N * p ^ (k * h) := by
  classical
  have hex : ∃ n, ∃ M, MvPowerSeries.coeff M D ≠ 0 ∧ (MvPowerSeries.coeff M D).valuation = n := by
    by_contra hc
    push Not at hc
    apply hD
    ext M
    by_contra hM
    exact hc _ M hM rfl
  obtain ⟨M0, hM0, hv0⟩ := Nat.find_spec hex
  set f : (Fin h →₀ ℕ) → ℂ_[p] := fun M => (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (MvPowerSeries.coeff M D) with hf
  have hf0 : f M0 ≠ 0 := by
    intro h0
    apply hM0
    rw [← norm_eq_zero, ← AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
    exact norm_eq_zero.2 h0
  have hmax : ∀ M, ‖f M‖ ≤ ‖f M0‖ := by
    intro M
    simp only [hf, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
    by_cases hM : MvPowerSeries.coeff M D = 0
    · rw [hM, norm_zero]; exact norm_nonneg _
    rw [PadicInt.norm_eq_zpow_neg_valuation hM, PadicInt.norm_eq_zpow_neg_valuation hM0]
    have hle : Nat.find hex ≤ (MvPowerSeries.coeff M D).valuation := Nat.find_min' hex ⟨M, hM, rfl⟩
    rw [← hv0] at hle
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact zpow_le_zpow_right₀ hp1 (neg_le_neg (by exact_mod_cast hle))
  obtain ⟨N, hN⟩ := (AbsoluteGrothendieck.ProPSurfaceGroupDuality.torsionZerosProportionBound_holds p).1 h f M0 hf0 hmax
  refine ⟨N, fun k => le_trans (Nat.mul_le_mul_right _ (Set.ncard_le_ncard ?_ ?_)) (hN k)⟩
  · rintro ζ ⟨hζ, hz⟩
    refine ⟨hζ, ?_⟩
    have hs := AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.seriesEvalTerm_summable (fun i => ζ i - 1)
      (fun i => AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B.norm_torsion_sub_one_lt_one (hζ i)) D
    have hev : ev p ζ D = ∑' M, AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.seriesEvalTerm (fun i => ζ i - 1) D M := rfl
    have := hs.hasSum
    rw [← hev, hz] at this
    exact this
  · exact (level_points_finite h k).subset fun ζ hζ => hζ.1

end
end AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂

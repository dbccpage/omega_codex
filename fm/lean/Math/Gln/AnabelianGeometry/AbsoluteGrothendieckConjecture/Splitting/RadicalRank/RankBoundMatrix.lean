import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.RankAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TrivialCharacterBasis.Statement

namespace AbsoluteGrothendieck.WeightTowerSplitting.R
open AbsoluteGrothendieck.WeightTowerSplitting AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices Polynomial
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem radicalRankPowerStep_of_rank_bounds (hPt : Pt_Cut p) (hR1 : R1_Cut p) (hCo : Cons.co_Cut p) (hGram : PointGramRankLeGenericRank p) (hBd : SenOperatorGaussNormBound p) :
    RadicalRankSecondStep p := by
  classical
  intro A act U N T s hG hP
  obtain ⟨q, t, m, w, e, π, g, μ, hR, hkz, hmJ, hwm, he, hm, hw, hπ, hg, hμ, hi1, hi2, -⟩ :=
    hCo A act hG.1 hP (hR1 A act U N T s hG hP)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hfin := hG.2.2.1
  set f : ℤ[X] := ∏ k ∈ hfin.toFinset.erase 0, (X - C k) with hf
  have hf0 : f.eval 0 ≠ 0 := by
    rw [hf, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun k hk => by simpa using (Finset.mem_erase.1 hk).1
  have hfk : ∀ k, k ≠ 0 → s k ≠ 0 → f.eval k = 0 := fun k h0 hk => by
    rw [hf, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, hfin.mem_toFinset.2 hk⟩) (by simp)
  have hdeg : f.natDegree ≤ Set.ncard {k | s k ≠ 0} := by
    refine (natDegree_prod_le _ _).trans ?_
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact Finset.card_erase_le
  set E : Matrix (Fin A.R) (Fin A.h) (padicIntMvPowerSeries p A.h) := Matrix.of fun r l => e l r with hE
  obtain ⟨n1, c, hc⟩ := hBd A.h A.R act N U T hG.2.1.1 ((g * μ) • π) E f
  have hT : ∀ i j, T i j ∈ openDiscConvergentSubring p A.h := fun i j r hr => hG.2.1.1.2.2.1 r hr i j
  have hG0 : ∀ ζ (hζ : Tor p ζ), evA p ζ (zA p (g * μ * (g * ((f.eval 0 : ℤ) : padicIntMvPowerSeries p A.h)))) =
      ev p ζ g * ev p ζ μ * (ev p ζ g * ((f.eval 0 : ℤ) : ℂ_[p])) := fun ζ hζ => by
    rw [evA_zA_eq_ev]
    simp only [← torsionEvalHom_apply hζ, map_mul, map_intCast]
  refine ⟨((g * μ) • π).map (zA p) * aeval T f * E.map (zA p), zA p (g * μ * (g * ((f.eval 0 : ℤ) : padicIntMvPowerSeries p A.h))),
    f.natDegree, n1, |c|, by omega, ?_, fun n hn => ⟨⟨zA_mem_H _ _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ n),
      (polyradiusGaussNorm_zA_le_one (OpenSubgroupModule.Sen.radius_pos_and_lt_one n).1 (OpenSubgroupModule.Sen.radius_pos_and_lt_one n).2 _).trans (Real.one_le_rpow hp1 (abs_nonneg c))⟩,
      fun i j => ⟨(hc n hn i j).1, (hc n hn i j).2.trans
        (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [le_abs_self c]))⟩⟩, fun n _ ζ hζn => ?_⟩
  · rw [hG0 1 ap_tor_one]
    exact mul_ne_zero (mul_ne_zero hg hμ) (mul_ne_zero hg (Int.cast_ne_zero.2 hf0))
  have hζ : Tor p ζ := ⟨n, hζn⟩
  have hF := matrix_aeval_mem_and_map_eval_aeval hζ T hT f
  have e1 := matrix_mul_mem_and_map_eval_mul hζ (((g * μ) • π).map (zA p)) (aeval T f) (fun i j => zA_mem_H _) hF.1
  have e2 := matrix_mul_mem_and_map_eval_mul hζ _ (E.map (zA p)) e1.1 (fun i j => zA_mem_H _)
  have e3 : (((g * μ) • π).map (zA p)).map (evA p ζ) = (ev p ζ g * ev p ζ μ) • π.map (ev p ζ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, evA_zA_eq_ev]
    simp only [← torsionEvalHom_apply hζ, map_mul]
  have e4 : (E.map (zA p)).map (evA p ζ) = E.map (ev p ζ) := by
    ext i j
    simp only [Matrix.map_apply, evA_zA_eq_ev]
  rw [e2.2, e1.2, hF.2, e3, e4, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
  constructor
  · have r1 : (fun i => ζ i - 1) ᵥ* π.map (ev p ζ) = ev p ζ g • A.dz ζ := by
      funext r
      have := congrArg (torsionEvalHom hζ) (hπ (Pi.single r 1))
      rw [map_mul, torsionEvalHom_apply, torsionEvalHom_apply, torsionEvalHom_apply, ap_ev_d A hζ, eval_pi_single_one hζ, dotProduct_single_one, ← torsionEvalHom_apply hζ,
        map_sum] at this
      simpa only [map_mul, torsionEvalHom_apply, ap_ev_X hζ, Matrix.mulVec_single_one,
        Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using this
    have r2 : A.dz ζ ᵥ* E.map (ev p ζ) = fun i => ζ i - 1 := by
      funext l
      rw [← ap_ev_X hζ, ← he l, ap_ev_d A hζ]
      rfl
    rw [Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, r1, Matrix.smul_vecMul, ← Matrix.vecMul_vecMul,
      vecMul_aeval_of_vecMul_eq_zero _ _ (senOperatorPreservesCycles_holds p A act U N T s hG hPt ζ hζ), Matrix.smul_vecMul, r2, hG0 ζ hζ, smul_smul, smul_smul,
      mul_assoc (ev p ζ g * ev p ζ μ)]
  · by_cases h0 : ev p ζ g * ev p ζ μ = 0
    · rw [h0, zero_smul, Matrix.rank_zero]
      exact Nat.zero_le _
    · have := rank_at_torsion_point_add_le hPt hGram hG f hfk m w π hmJ hwm hm hw hζ (hi1 ζ hζ (left_ne_zero_of_mul h0))
        (hi2 ζ hζ (right_ne_zero_of_mul h0)) (E.map (ev p ζ))
      rw [Matrix.smul_eq_diagonal_mul]
      refine (Matrix.rank_mul_le_right _ _).trans ?_
      omega

end
end AbsoluteGrothendieck.WeightTowerSplitting.R

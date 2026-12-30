import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CuspRelations

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem evalCpPowerSeries_C {n : ℕ} (z : Fin n → ℂ_[p]) (a : ℂ_[p]) : evalCpPowerSeries p z (C a) = a := by
  classical
  unfold evalCpPowerSeries
  rw [tsum_eq_single 0 fun M hM => by rw [coeff_C, if_neg hM, zero_mul]]
  simp

theorem evalCpPowerSeries_directionalDerivation {n : ℕ} {r : ℝ} (hr : 0 < r) {z : Fin n → ℂ_[p]} (hz : ∀ m, ‖z m‖ ≤ r)
    (y : Fin n → ℂ_[p]) {f : MvPowerSeries (Fin n) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] n r) :
    evalCpPowerSeries p z (directionalDerivation p y f) = ∑ i, y i * evalCpPowerSeries p z (invariantDerivationPadicComplex p i f) := by
  have key := co_ev_sum p hz Finset.univ (fun i => C (y i)) (fun i => invariantDerivationPadicComplex p i f)
    (fun i => isRestricted_C _ (y i)) (fun i => invariantDerivation_mem_tateAlgebraEqualRadius p hr hf i)
  unfold directionalDerivation
  simp only [smul_eq_C_mul]
  rw [key.2]
  simp only [evalCpPowerSeries_C]

theorem firstOrderMinorBoundOfParts_holds : firstOrderMinorBoundOfParts p := by
  intro hP1 hP2 hRankTw hRank0 hEv0 hMinorT hEvMin hCusp hD3 hDM hE hK H0 V _ _ _ _ _ _ g gen ρ e hp2 hHyp
    H a U hFox C0 y
  have hX1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hX0 : (0 : ℝ) < p := by linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = ∑ i, ‖y i‖ := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.logb p (max Y 1) := ⟨_, rfl⟩
  have hYL : Y ≤ (p : ℝ) ^ L := by
    rw [hLdef, Real.rpow_logb hX0 hX1.ne' (lt_of_lt_of_le one_pos (le_max_right Y 1))]
    exact le_max_left Y 1
  refine ⟨((g * 2 : ℕ) : ℝ) + 2 + ((g + 1 : ℕ) : ℝ) * max C0 0 + L, ?_⟩
  intro k Th hM hD hTh hyP I J hI hJ
  obtain ⟨A, hAdef⟩ : ∃ A, A = oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th := ⟨_, rfl⟩
  have hr0 : 0 < torsionPointRadius p k := torsionRadius_pos (p := p) k
  have hAm : ∀ i j, A i j ∈ tateAlgebraEqualRadius ℂ_[p] (g * 2) (torsionPointRadius p k) := by
    rw [hAdef]; exact co_A_mem p hp2 k Th hM
  have hev0 := hEv0 (g * 2) (g * 2) (sharpRootEpsilonSubOne p hp2 k) Th y
  rw [← hAdef] at hev0
  have hrank : ∀ z, isLevelTorsionPoint p k z → g * 2 - g ≤ Module.finrank ℂ_[p]
      (LinearMap.ker (Matrix.toLin' (seriesMatrixEval p z A))) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [hev0.1]
      exact hRank0 ℂ_[p] g _ (hP1 H0 V g gen ρ e hp2 hHyp H a U hFox k Th hM hD)
        (hP2 H0 V g gen ρ e hp2 hHyp H a U hFox k Th hM hD)
    · rw [hAdef]
      exact hRankTw H0 V g gen ρ e hp2 hHyp H a U hFox k Th hM hD z hz hz0
  have htor : ∀ z : Fin (g * 2) → ℂ_[p], isLevelTorsionPoint p k z → ∀ m, ‖z m‖ ≤ torsionPointRadius p k :=
    fun z hz m => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k (z m) (hz m)
  have hΦm : ∀ J2 : Finset (Fin (g * 2)),
      sortedMinor (g + 1) A I J2 ∈ tateAlgebraEqualRadius ℂ_[p] (g * 2) (torsionPointRadius p k) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p k) (sortedMinor (g + 1) A I J2) ≤
        (max 1 (matrixSupNorm Th)) ^ (g + 1) := by
    intro J2; rw [hAdef]; exact hMinorT hp2 (g * 2) (g * 2) (g + 1) k Th hM I J2
  have hΦ0 : ∀ J2, ∀ z, isLevelTorsionPoint p k z → evalCpPowerSeries p z (sortedMinor (g + 1) A I J2) = 0 := by
    intro J2 z hz
    rw [(hEvMin (g * 2) (g * 2) (g + 1) k A hAm z hz y I J2).1]
    exact hD3 ℂ_[p] (g * 2) g _ (hrank z hz) I J2
  have hc := fun (J2 : Finset (Fin (g * 2))) (i : Fin (g * 2)) =>
    hE (g * 2) k (sortedMinor (g + 1) A I J2) (hΦm J2).1 (hΦ0 J2) i
  choose c hcb hcv using hc
  obtain ⟨yJ, hyJ⟩ : ∃ yJ : Finset (Fin (g * 2)) → (Fin (g * 2) → ZMod (p ^ k)) → ℂ_[p],
      yJ = fun J2 a' => ∑ i, y i * c J2 i a' := ⟨_, rfl⟩
  have hevD : ∀ J2, ∀ z, isLevelTorsionPoint p k z →
      evalCpPowerSeries p z (directionalDerivation p y (sortedMinor (g + 1) A I J2)) =
        ∑ a', yJ J2 a' * ∏ m, (1 + z m) ^ (a' m).val := by
    intro J2 z hz
    rw [evalCpPowerSeries_directionalDerivation p hr0 (htor z hz) y (hΦm J2).1]
    have h1 : ∀ i, y i * evalCpPowerSeries p z (invariantDerivationPadicComplex p i (sortedMinor (g + 1) A I J2)) =
        ∑ a', y i * (c J2 i a' * ∏ m, (1 + z m) ^ (a' m).val) := fun i => by
      rw [hcv J2 i z hz, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hyJ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have ht0 : isLevelTorsionPoint p k (0 : Fin (g * 2) → ℂ_[p]) := fun m => by simp
  have hδ : minorEpsCoeff (g + 1) (1 - senMatrixConstTerm p Th) (-firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 k) Th y) I J =
      ∑ a', yJ J a' := by
    rw [← hev0.1, ← hev0.2, ← (hEvMin (g * 2) (g * 2) (g + 1) k A hAm 0 ht0 y I J).2,
      hevD J 0 ht0]
    simp
  have hM1 : max 1 (matrixSupNorm Th) ≤ (p : ℝ) ^ ((k : ℝ) + max C0 0) := by
    refine max_le (Real.one_le_rpow hX1.le (by positivity)) (hTh.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith [le_max_left C0 0])
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (p : ℝ) ^ (((g * 2 : ℕ) : ℝ) + 2 - (k : ℝ)) *
      ((p : ℝ) ^ ((k : ℝ) + max C0 0)) ^ (g + 1) := ⟨_, rfl⟩
  have hcB : ∀ J2 i a', ‖c J2 i a'‖ ≤ Bc := by
    intro J2 i a'
    refine (hcb J2 i a').trans ?_
    rw [hBc]
    gcongr
    exact (hΦm J2).2.trans (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hM1 _)
  have hyB : ∀ J2 a', ‖yJ J2 a'‖ ≤ Y * Bc := by
    intro J2 a'
    rw [hyJ]
    refine (norm_sum_le _ _).trans ?_
    rw [hYdef, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hcB J2 i a') (norm_nonneg _)
  obtain ⟨s, q, π, rh, hs, -, hform, hrel⟩ :=
    hCusp H0 V g gen ρ e hp2 hHyp H a U hFox k Th hM hD
  rw [← hAdef] at hrel
  have hKrel : ∀ J' : Finset (Fin (g * 2)), J'.card + 1 = g + 1 → ∀ ζ : Fin (g * 2) → ℂ_[p],
      (∀ m, ζ m ^ (p ^ k) = 1) →
      ∑ i ∈ Finset.univ \ J', (insertionSign J' i : ℂ_[p]) * contractionCoeffAtRoots p s q π i ζ *
        groupRingEvalAtRoots p (yJ (insert i J')) ζ = 0 := by
    intro J' hJ' ζ hζ
    obtain ⟨z, hz⟩ : ∃ z : Fin (g * 2) → ℂ_[p], z = fun m => ζ m - 1 := ⟨_, rfl⟩
    have hζz : ∀ m, 1 + z m = ζ m := fun m => by rw [hz]; ring
    have hzt : isLevelTorsionPoint p k z := fun m => by rw [hζz]; exact hζ m
    have hmain := (hDM ℂ_[p] (g * 2) g (seriesMatrixEval p z A) (seriesMatrixEval p z (directionalDerivationMatrix p y A))
      (seriesVectorEval p z rh) (seriesVectorEval p z (directionalDerivationVector p y rh)) (hrank z hzt) (hrel y hyP z hzt).1
      (hrel y hyP z hzt).2 I J' hI (by omega)).1
    rw [← Finset.compl_eq_univ_sdiff]
    rw [← hmain]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : seriesVectorEval p z rh i = contractionCoeffAtRoots p s q π i ζ := by
      simp only [seriesVectorEval, contractionCoeffAtRoots]
      rw [hform z hzt i]
      simp only [hζz]
      rw [hz]
    have e2 : minorEpsCoeff (g + 1) (seriesMatrixEval p z A) (seriesMatrixEval p z (directionalDerivationMatrix p y A)) I
        (insert i J') = groupRingEvalAtRoots p (yJ (insert i J')) ζ := by
      rw [← (hEvMin (g * 2) (g * 2) (g + 1) k A hAm z hzt y I (insert i J')).2,
        hevD _ z hzt]
      simp only [groupRingEvalAtRoots, hζz]
    rw [e1, e2]
  have hε : ∀ (J' : Finset (Fin (g * 2))) (i : Fin (g * 2)), i ∉ J' →
      (insertionSign J' i : ℂ_[p]) ≠ 0 := fun J' i _ => by
    unfold insertionSign
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hKJ := hK (g * 2) k (g + 1) yJ (Y * Bc) s q π (fun J' i => (insertionSign J' i : ℂ_[p]))
    hs hε hyB hKrel J hJ
  rw [hδ]
  refine hKJ.trans ?_
  have e1 : ((p : ℝ)⁻¹) ^ ((g + 1) * k) = (p : ℝ) ^ (-(((g + 1) * k : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hX0.le, Real.rpow_natCast, inv_pow]
  have e2 : ((p : ℝ) ^ ((k : ℝ) + max C0 0)) ^ (g + 1) =
      (p : ℝ) ^ (((k : ℝ) + max C0 0) * ((g + 1 : ℕ) : ℝ)) :=
    (Real.rpow_mul_natCast hX0.le _ _).symm
  rw [hBc, e1, e2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYL (by positivity))
    (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
  congr 1
  push_cast
  ring

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core

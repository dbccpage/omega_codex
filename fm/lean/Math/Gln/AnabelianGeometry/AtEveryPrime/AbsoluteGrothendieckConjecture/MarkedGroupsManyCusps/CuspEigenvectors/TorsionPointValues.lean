import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.TorsionPointValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CuspRelations


namespace AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem oneSubSenMatrix_eval_eq_eval_zeroCuspCoords_atEveryPrime (hp2 : 2 ≤ p) {g m : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))}
    (hM : ModN p H a U) (k : ℕ)
    (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p])
    (hIsMat : isNullColMatrix Th) (hDer : isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U k) Th)
    (z : Fin (g * 2 + m) → ℂ_[p]) (hz : isLevelTorsionPoint p k z) :
    seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) =
      seriesMatrixEval p (zeroCuspCoords p z) (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) := by
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨hMod, hH, -⟩ := hM
  obtain ⟨ha1, hac⟩ := mod_cong p hMod k
  set Hz := torsionPointFixingSubgroup p H a k ha1 hMod.2.1 with hHzdef
  have hHzH : Hz ≤ H := torsionPointFixingSubgroup_le p H a k ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hMod.1 k ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a k σ := torsionPointFixingSubgroup_fixes p H a k ha1 hMod.2.1
  have hz0 := tors_zeroCuspCoords p hz
  have hD1 := (senMatrix_at_torsion_point_atEveryPrime p hp3 H Hz a U k z Th hMod hz hHzo hHzH hHzF hIsMat hDer).1
  have hD2 := (senMatrix_at_torsion_point_atEveryPrime p hp3 H Hz a U k (zeroCuspCoords p z) Th hMod hz0 hHzo hHzH hHzF hIsMat hDer).1
  have hV : ∀ σ ∈ Hz, fibreMatrix p U z σ = fibreMatrix p U (zeroCuspCoords p z) σ := by
    intro σ hσ
    funext i j
    obtain ⟨-, -, -, h4, -⟩ := hH σ (hHzH hσ)
    unfold fibreMatrix evalPadicIntSeries
    refine tsum_congr fun M => ?_
    by_cases hM0 : ∃ c, M (cu g c) ≠ 0
    · obtain ⟨c, hc⟩ := hM0
      rw [h4 i j M c hc]
      simp
    · simp only [not_exists, not_not] at hM0
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      refine Fin.addCases (fun i' => ?_) (fun c => ?_) l
      · rw [show (Fin.castAdd m i' : Fin (g * 2 + m)) = ab m i' from rfl, zeroCuspCoords_ab]
      · rw [show (Fin.natAdd (g * 2) c : Fin (g * 2 + m)) = cu g c from rfl, hM0 c]
        simp
  have hT := derivEqOfAgreeOnOpen_holds p (Fin (g * 2 + m)) Hz Hz (fibreMatrix p U z) (fibreMatrix p U (zeroCuspCoords p z)) _ _
    hHzo le_rfl hV hD1 hD2
  have key : ∀ w : Fin (g * 2 + m) → ℂ_[p], (∀ l, ‖w l‖ ≤ torsionPointRadius p k) → ∀ i j,
      evalCpPowerSeries p w (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th i j) =
        (if i = j then 1 else 0) - senMatrixAt p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) w Th i j := by
    intro w hw i j
    have hA := oneSubSenMatrix_mem_tateAlgebra_atEveryPrime p hp2 k Th hIsMat i j
    have hTm : senMatrixSeries p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th i j ∈ tateAlgebraEqualRadius ℂ_[p] (g * 2 + m) (torsionPointRadius p k) :=
      (senMatrix_mem_tateAlgebra_gaussNorm_le_atEveryPrime p hp3 k Th hIsMat i j).1
    have h1 : oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th i j + senMatrixSeries p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th i j =
        if i = j then 1 else 0 := by
      simp [oneSubSenMatrix, Matrix.one_apply]
    have := evalCpPowerSeries_add p hw hA hTm
    rw [h1] at this
    have h2 : evalCpPowerSeries p w (if i = j then (1 : MvPowerSeries (Fin (g * 2 + m)) ℂ_[p]) else 0) =
        if i = j then 1 else 0 := by
      split_ifs
      · exact evalCpPowerSeries_one p w
      · exact evalCpPowerSeries_zero p w
    rw [h2] at this
    rw [this]
    simp only [senMatrixAt]
    ring
  have hzr : ∀ l, ‖z l‖ ≤ torsionPointRadius p k := fun l => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k (z l) (hz l)
  have hzr0 : ∀ l, ‖zeroCuspCoords p z l‖ ≤ torsionPointRadius p k := fun l => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k _ (hz0 l)
  ext i j
  simp only [seriesMatrixEval, Matrix.of_apply]
  rw [key z hzr, key _ hzr0, hT]

end

end AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations

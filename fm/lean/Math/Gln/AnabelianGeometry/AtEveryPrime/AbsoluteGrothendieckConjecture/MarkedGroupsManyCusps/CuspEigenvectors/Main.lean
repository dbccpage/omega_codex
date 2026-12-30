import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.EigenvectorRelation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.EigenvectorValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.TorsionPointValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements


namespace AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cuspRelationsAtTorsionPoints_holds_atEveryPrime : CuspRelationsAtTorsionPointsAtEveryPrime p := by
  intro hNAT hp2 g m H a U hM k Th hIsMat hDer hPP
  have hTz := oneSubSenMatrix_eval_eq_eval_zeroCuspCoords_atEveryPrime p hp2 hM k Th hIsMat hDer
  obtain ⟨P', hN1, hN2, hN3, hAE⟩ := exists_transpose_derivative_eigenvector_relation_atEveryPrime p hNAT hp2 hM k Th hIsMat hDer
  obtain ⟨-, hH, rh, s, q, π, hs, hrc, hrY, hval, hlin, hrh⟩ := hM
  have hEc : ∀ c, oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th *ᵥ (fun i => seriesToPadicComplex p (cuspEigenvector p g m c i)) =
      fun i => logDerivation p P' (seriesToPadicComplex p (cuspEigenvector p g m c i)) :=
    fun c => hAE (cuspEigenvector p g m c) (fun σ hσ => (hH σ hσ).2.2.2.2 c)
  have hErh := hAE rh hrh
  set P := senMatrixConstTerm p Th with hPdef
  have hc0 : ∀ c kk, ∑ j, (1 - P) kk j * (if j = cu g c then (1 : ℂ_[p]) else 0) = 0 := by
    intro c kk
    have := constant_coeff_of_oneSubSenMatrix_mulVec_eq p _ Th P' _ (hEc c) kk
    simp only [vc_c0] at this
    exact this
  have hPcol := projector_cusp_column p P hc0
  have hc1 : ∀ c l kk, ∑ j, (1 - P) kk j * (if j = cu g c ∧ l = cu g c then (1 : ℂ_[p]) else 0) -
        ∑ j, senMatrixLinearCoeff p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th l kk j * (if j = cu g c then (1 : ℂ_[p]) else 0) =
      ∑ j, P' l j * (if kk = cu g c ∧ j = cu g c then (1 : ℂ_[p]) else 0) := by
    intro c l kk
    have := linear_coeff_of_oneSubSenMatrix_mulVec_eq p _ Th P' _ (hEc c) l kk
    simp only [vc_c0, vc_c1] at this
    exact this
  have hDcol := derivative_cusp_column p P P' (fun l => senMatrixLinearCoeff p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th l) hPcol hc1
  have hr0a : ∀ i, coeff 0 (seriesToPadicComplex p (rh (ab m i))) = 0 := by
    intro i
    have h0 := hval 0 0 (fun _ => by simp) i
    rw [show evalPadicIntSeries p 0 (rh (ab m i)) = evalCpPowerSeries p 0 (seriesToPadicComplex p (rh (ab m i))) from rfl,
      ev0_eq] at h0
    simpa using h0
  have hr0c : ∀ c, coeff 0 (seriesToPadicComplex p (rh (cu g c))) = 1 := fun c => by
    rw [hrc c]; exact toC_one_c0 p
  have hr1c : ∀ l c, coeff (Finsupp.single l 1) (seriesToPadicComplex p (rh (cu g c))) = 0 := fun l c => by
    rw [hrc c]; exact toC_one_c1 p l
  have hcuspAbEntryZero : ∀ c i, coeff (Finsupp.single (cu g c) 1) (seriesToPadicComplex p (rh (ab m i))) = 0 := by
    intro c i
    rw [coeff_seriesToPadicComplex, hrY (ab m i) (Finsupp.single (cu g c) 1) c (by simp), map_zero]
  have hrh1 := fun l kk => linear_coeff_of_oneSubSenMatrix_mulVec_eq p _ Th P' _ hErh l kk
  have hab := rank_ab p P P' (fun l => senMatrixLinearCoeff p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th l)
    (fun j => coeff 0 (seriesToPadicComplex p (rh j))) (fun l j => coeff (Finsupp.single l 1) (seriesToPadicComplex p (rh j)))
    s π hPP hN1 hN2 hN3 hPcol hDcol hr0a hr0c hr1c (fun l i => hlin i l) hcuspAbEntryZero hrh1 hs
  refine ⟨rank_projector_eq_genus_add p P hPP hPcol hab, hTz, s, q k, π, hs, fun y hy => ?_⟩
  obtain ⟨hyc, hyP'⟩ := cusp_eq_zero_of_vecMul_projector_eq_zero p P P' (fun l => senMatrixLinearCoeff p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th l)
    (fun j => coeff 0 (seriesToPadicComplex p (rh j))) (fun l j => coeff (Finsupp.single l 1) (seriesToPadicComplex p (rh j)))
    s π hPP hN1 hN2 hN3 hPcol hDcol hr0a hr0c hr1c (fun l i => hlin i l) hcuspAbEntryZero hrh1 y hy
  refine ⟨hyc, fun z hz hz0 => ⟨fun c => ?_, ?_⟩⟩
  · obtain ⟨e1, e2⟩ := torsion_point_relations_of_eigenvector_atEveryPrime p hp2 k Th hIsMat P' y hyP' _
      (fun j => co_toC_mem p k _) (hEc c) z hz
    obtain ⟨v1, v2⟩ := ev_vc p c z (cuspEigenvector_zeroCuspCoords_zero p hz0 c) y (hyc c)
    rw [v1] at e1
    rw [v1, v2, Matrix.mulVec_zero, zero_add] at e2
    exact ⟨e1, e2⟩
  · obtain ⟨e1, e2⟩ := torsion_point_relations_of_eigenvector_atEveryPrime p hp2 k Th hIsMat P' y hyP' _
      (fun j => co_toC_mem p k _) hErh z hz
    exact ⟨_, _, fun i => hval k z hz i, e1, e2⟩

end

end AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations

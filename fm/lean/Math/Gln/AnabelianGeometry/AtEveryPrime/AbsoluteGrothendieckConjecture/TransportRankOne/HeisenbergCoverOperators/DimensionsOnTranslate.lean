import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.DimensionsOnTranslate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.EigenvaluesOnTranslate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.Main

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem translateEigensectionDimensions_of_memKer_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hU : ClassesEqOnTorsionTranslatesAtEveryPrime p) (hUh : PullbackFormsSpanAnnihilatorAtEveryPrime p) (hIso : KernelClassesInvariantAtEveryPrime p) (hFun : FunAuxiliaryStatement p)
    (hSh : TorsionTranslationRingHom p) (hKE : eigensectionMemKerOnTranslateAtEveryPrime p) : translateEigensectionDimensionsAtEveryPrime p := by
  intro X M z k i0 l0 k' M' ψ v π hcov x hx
  obtain ⟨hF, hL, -, -, -, hV, hψ, -, -, -, -, hπ⟩ := hcov
  obtain ⟨xs, hxs⟩ := U_at_atEveryPrime hEx hU hUh z k' π hV hπ
  have hζ : IsPrimePowerTorsionPoint p (addCharBasisValues p ψ) := ⟨k, fun i => hψ _⟩
  have h1 : IsPrimePowerTorsionPoint p (1 : Fin M'.h → ℂ_[p]) := ⟨0, fun i => by simp⟩
  obtain ⟨w, hw⟩ := hxs (addCharBasisValues p ψ) hζ
  obtain ⟨w1, hw1⟩ := hxs 1 h1
  have hA := hKE X M M' z k' π hF hL hV hπ (addCharBasisValues p ψ) hζ x hx
  have hB := hKE X M M' z k' π hF hL hV hπ 1 h1 x hx
  have hres : ∀ f, res p z.G.io (fun a => z.β (π a)) 1 f = onS z.G.io (fun a => z.β (π a)) f := fun f => by
    rw [res, (hSh M'.h).2.1 f]
  have hes := (hFun z.G.CC z.G.io M'.h (fun a => z.β (π a)) z.G.io_norm
    (fun a => beta_pull_lin_atEveryPrime z π a)).2.2.2.2.2.2.2.2.1
  have hT1 : M'.T.map (res p z.G.io (fun a => z.β (π a)) 1) = M'.T.map (onS z.G.io (fun a => z.β (π a))) := by
    ext i j
    simp only [Matrix.map_apply, hres]
  have hδ1 : (fun r => res p z.G.io (fun a => z.β (π a)) 1 (iA p (th p (M'.ab (M'.b r)))) - 1) =
      fun r => es (z.β (π (M'.ab (M'.b r)))) - 1 := by
    funext r
    rw [hres, ← hes]
    rfl
  have hK1 : EigensectionsInKernelDelta p (fun a => z.β (π a)) (M'.T.map (res p z.G.io (fun a => z.β (π a)) 1))
      (fun r => res p z.G.io (fun a => z.β (π a)) 1 (iA p (th p (M'.ab (M'.b r)))) - 1) x =
      KK (fun a => z.β (π a)) (M'.T.map (onS z.G.io (fun a => z.β (π a)))) (fun r => M'.ab (M'.b r)) x := by
    rw [hT1, hδ1]
    exact KZ_expSeries_sub_one_eq_KK _ _ _ x
  refine ((LinearEquiv.ofEq _ _ hA).finrank_eq).trans ?_
  rw [(hw.2.2.2.2 x).2.2.2, ← (hw1.2.2.2.2 x).2.2.2]
  refine ((LinearEquiv.ofEq _ _ hB).finrank_eq).symm.trans ?_
  refine ((LinearEquiv.ofEq _ _ hK1).finrank_eq).trans ?_
  exact hIso X M M' z k' π hV hπ x

theorem levelOperators_of_eigensectionMemKer_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hU : ClassesEqOnTorsionTranslatesAtEveryPrime p) (hHEI : HeisenbergInvariantCharacterCommutatorAtEveryPrime p) (hIso : KernelClassesInvariantAtEveryPrime p)
    (hFun : FunAuxiliaryStatement p) (hSh : TorsionTranslationRingHom p) (hDe : weightFormsDescendAtEveryPrime p) (hKE : eigensectionMemKerOnTranslateAtEveryPrime p) (hC : generatorOperatorsExistAtEveryPrime p) :
    EigenvalueShiftOperatorsExistAtEveryPrime p :=
  levelOperators_of_formDescent_atEveryPrime hEx hU hHEI hDe (translateEigensectionDimensions_of_memKer_atEveryPrime hEx hU (pullbackFormsIndependence_of_weightFormsDescend_atEveryPrime hDe) hIso hFun hSh hKE) hC

theorem coverOperatorsImplication_of_three_parts_atEveryPrime (hDe : weightFormsDescendAtEveryPrime p) (hKE : eigensectionMemKerOnTranslateAtEveryPrime p) (hC : generatorOperatorsExistAtEveryPrime p) : HeisenbergOperatorsReductionAtEveryPrime p :=
  fun hEx hFun _ _ hU _ hIso _ _ hSh hHEI => levelOperators_of_eigensectionMemKer_atEveryPrime hEx hU hHEI hIso hFun hSh hDe hKE hC

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.IndependenceFromDescent

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def translateEigensectionDimensions : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (k : ℕ) (i0 l0 : Fin M.h) (k' : ℕ) (M' : Mod X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), isHeisenbergCover₂ p z k i0 l0 k' M' ψ v π →
    ∀ x, z.Cl x → Module.finrank z.G.CC (EigensectionsInKernelDelta p (fun a => z.β (π a)) (senMatrixOnTranslate p z π ψ) (deltaRowOnTranslate p z π ψ) x) = z.m x

variable {p}

theorem translateData_of_dimensions (hEx : GenusZeroDataExist p) (hU : ClassesEqOnTorsionTranslates p) (hUh : PullbackFormsSpanAnnihilator p) (hD : translateEigensectionDimensions p) : idempotentAndTranslateDimensions p :=
  fun X M z k i0 l0 k' M' ψ v π hcov =>
    ⟨senMatrixOnTranslate_constantCoeff_idempotent hEx hU hUh z k i0 l0 k' M' ψ v π hcov, hD X M z k i0 l0 k' M' ψ v π hcov⟩

theorem levelOperators_of_pullbackFormsIndependence (hEx : GenusZeroDataExist p) (hU : ClassesEqOnTorsionTranslates p) (hHEI : HeisenbergInvariantCharacterCommutator p) (hUh : PullbackFormsSpanAnnihilator p)
    (hD : translateEigensectionDimensions p) (hC : generatorOperatorsExist p) : EigenvalueShiftOperatorsExist p :=
  levelOperators_of_translateData hEx hHEI (translateData_of_dimensions hEx hU hUh hD) hC

theorem levelOperators_of_formDescent (hEx : GenusZeroDataExist p) (hU : ClassesEqOnTorsionTranslates p) (hHEI : HeisenbergInvariantCharacterCommutator p) (hDe : weightFormsDescend p)
    (hD : translateEigensectionDimensions p) (hC : generatorOperatorsExist p) : EigenvalueShiftOperatorsExist p :=
  levelOperators_of_pullbackFormsIndependence hEx hU hHEI (pullbackFormsIndependence_of_weightFormsDescend hDe) hD hC

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂

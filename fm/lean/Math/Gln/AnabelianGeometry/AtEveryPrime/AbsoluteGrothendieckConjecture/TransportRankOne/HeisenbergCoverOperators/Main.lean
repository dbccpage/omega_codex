import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.IndependenceFromDescent

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def translateEigensectionDimensionsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (i0 l0 : Fin M.h) (k' : ℕ) (M' : ModAtEveryPrime X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), isHeisenbergCover₂AtEveryPrime p z k i0 l0 k' M' ψ v π →
    ∀ x, z.Cl x → Module.finrank z.G.CC (EigensectionsInKernelDelta p (fun a => z.β (π a)) (senMatrixOnTranslateAtEveryPrime p z π ψ) (deltaRowOnTranslateAtEveryPrime p z π ψ) x) = z.m x
variable {p}

theorem translateData_of_dimensions_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hU : ClassesEqOnTorsionTranslatesAtEveryPrime p) (hUh : PullbackFormsSpanAnnihilatorAtEveryPrime p) (hD : translateEigensectionDimensionsAtEveryPrime p) : idempotentAndTranslateDimensionsAtEveryPrime p :=
  fun X M z k i0 l0 k' M' ψ v π hcov =>
    ⟨senMatrixOnTranslate_constantCoeff_idempotent_atEveryPrime hEx hU hUh z k i0 l0 k' M' ψ v π hcov, hD X M z k i0 l0 k' M' ψ v π hcov⟩

theorem levelOperators_of_pullbackFormsIndependence_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hU : ClassesEqOnTorsionTranslatesAtEveryPrime p) (hHEI : HeisenbergInvariantCharacterCommutatorAtEveryPrime p) (hUh : PullbackFormsSpanAnnihilatorAtEveryPrime p)
    (hD : translateEigensectionDimensionsAtEveryPrime p) (hC : generatorOperatorsExistAtEveryPrime p) : EigenvalueShiftOperatorsExistAtEveryPrime p :=
  levelOperators_of_translateData_atEveryPrime hEx hHEI (translateData_of_dimensions_atEveryPrime hEx hU hUh hD) hC

theorem levelOperators_of_formDescent_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hU : ClassesEqOnTorsionTranslatesAtEveryPrime p) (hHEI : HeisenbergInvariantCharacterCommutatorAtEveryPrime p) (hDe : weightFormsDescendAtEveryPrime p)
    (hD : translateEigensectionDimensionsAtEveryPrime p) (hC : generatorOperatorsExistAtEveryPrime p) : EigenvalueShiftOperatorsExistAtEveryPrime p :=
  levelOperators_of_pullbackFormsIndependence_atEveryPrime hEx hU hHEI (pullbackFormsIndependence_of_weightFormsDescend_atEveryPrime hDe) hD hC

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂

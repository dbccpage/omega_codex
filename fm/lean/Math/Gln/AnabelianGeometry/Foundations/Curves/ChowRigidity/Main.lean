import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Conditional
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Vanishing
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.DerivationIntegrality
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.VanishingUnderReduction
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.ReducedDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.ReducedBasis
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.IntegralBasis
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Specialization

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem chow_rigidity_of_derivation_reduction (hAR : DerivationReductionStep) (hAv0 : LocalEquationProperties) (hKa0 : KodairaSpencerStatement) (hDr : LocalEquationAuxiliaryB) (hLeR : LocalEquationAuxiliaryC) (hR2 : R2)
    (hDe2 : DerivationStatementTwo) (hRs : ResidueStatement) (hDe : DerivationStatement) : Chw :=
  chow_rigidity_of_lift_value
    (regularLiftDerivationValue_of_constantLiftValue (derivationPreservesValuationRing_of hKa0 hDe)
      (constantLiftValueVanishes_of (derivationReductionSpecialization_of hAv0.2.1 hLeR hR2) (derivationCommutesWithReduction_of hKa0 hDe)
        (reducedRiemannRochSpanned_of (riemannRochBasisIndepReduction_of hKa0 hDe) principalRiemannRochSpanDescent_holds hKa0 hDe) hRs)
      hAR hAv0 hLeR hR2 hDe2)
    hDr hAv0 hKa0

end PadicSections.G.Mv

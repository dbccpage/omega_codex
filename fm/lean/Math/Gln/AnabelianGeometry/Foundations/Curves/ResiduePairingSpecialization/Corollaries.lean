import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.FromParts
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.FromParts
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.RegularResidues
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.AdelesHalf

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem residuePairingSpecialization_of_existsMatchedAdele (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (h2 : ExistsMatchedAdele) : SrP :=
  residuePairingSpecialization_of_admissiblePairings (admissiblePairingsDifferIntegrally_of_pDivisibleDivisor (pDivisibleDivisorPairsIntegrally_of_cartierOperator hDe hCa)) h2

theorem adeleCorrespondence_of_cartier_of_pairingAdjoint (hCa : CartierOperatorStatement) (hLeR : LocalEquationAuxiliaryC) (h2 : ExistsLinearPairingAdjoint) : SrB :=
  adeleCorrespondence_of_linearPairingAdjoint h2 (pairingIndependentOfChoice_of_admissible hLeR pairingIndependentAdmissible_holds) (rationalPairingsSeparateForms_of_cartier hCa)

theorem pairingAdjointAdditive_of_pairsToZero (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hLeR : LocalEquationAuxiliaryC) (hP : SrP) (hd2 : RationalDivisorPairsToZero) :
    PairingAdjointAdditive :=
  pairingAdjointAdditive_of_rationalDivisorPairsToZero hDe hCa hLeR hP pairingIndependentAdmissible_holds hd2

theorem pairingAdjoint_cartier_compatible_of_specialization (hCa : CartierOperatorStatement) (hP : SrP) : CartierCompatibilityAdeles := pairingAdjoint_cartier_compatible hCa hP


end PadicSections.G.Mv

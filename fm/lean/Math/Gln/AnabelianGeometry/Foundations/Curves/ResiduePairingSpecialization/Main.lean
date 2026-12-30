import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.AdmissibleForAllReductions

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem residuePairingSpecialization_of_localEquation (hLeR : LocalEquationAuxiliaryC) (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) : SrP := residuePairingSpecialization_of_cartierOperator hDe hCa hLeR

theorem pairingAdjoint_cartier_compatible_of_premises (hLeR : LocalEquationAuxiliaryC) (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) : CartierCompatibilityAdeles :=
  pairingAdjoint_cartier_compatible hCa (residuePairingSpecialization_of_localEquation hLeR hDe hCa)


end PadicSections.G.Mv

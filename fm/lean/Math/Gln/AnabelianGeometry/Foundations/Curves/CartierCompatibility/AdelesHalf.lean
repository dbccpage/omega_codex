import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.AdelesFirstClause
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.ThirdClause

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pairingAdjoint_cartier_compatible (hCa : CartierOperatorStatement) (hP : SrP) : CartierCompatibilityAdeles :=
  cartierCompatibilityAdeles_of_parts hCa hP (rationalPairingsSeparateForms_of_cartier hCa) (adeleCorrespondencePow_of_cartier hCa) (frobeniusCartierPairing_of_cartier hCa)

end PadicSections.G.Mv

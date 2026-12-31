import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness

namespace PadicSections
namespace K

open V

theorem picDivisibleCharZeroOrFinite_holds₂ : Pic0DivisibleCharZeroOrAlgOverFinite := picDivisible_of_divisible_finiteFieldClosure picZero_divisible_finiteField_closure

theorem picTorsionFiniteCharZeroOrFinite_holds₂ : PicTorsionFiniteCharZeroOrAlgOverFinite := ClTorC_fin

theorem picTorsionCardCharZeroOrFinite_holds₂ : PicTorsionCardCharZeroOrAlgOverFinite := picTorsionCard_of_card_finiteFieldClosure picZero_torsion_card_finiteField_closure

theorem picTorsionCardOverPrimeClosure_holds : PicTorsionCardOverPrimeClosure.{0} := by
  intro k F _ _ _ _ hs hF g hg N hN hN0
  exact picTorsionCardCharZeroOrFinite_holds₂ k F (hs.elim (fun h => Or.inl h.1) Or.inr) hF g hg N hN hN0

end K
end PadicSections

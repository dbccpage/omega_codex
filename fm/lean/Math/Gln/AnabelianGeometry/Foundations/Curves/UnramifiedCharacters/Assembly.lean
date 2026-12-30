import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G

open B

theorem GrdOne2A0Glue_of (hG : PowerCommutatorQuotientCharacterCount) (hC : UnramifiedCharacterCount) : UnramifiedKernelOpenIndex := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hs S hCv hGrp O hO hIn N hN gN hgN
  haveI := twT_isGalois k₁ L A l (Set.range S)
  haveI : T2Space (towerGaloisGroup₂ k₁ L A l (Set.range S)) := krullTopology_t2
  exact hG (towerGaloisGroup₂ k₁ L A l (Set.range S)) l (2 * gN.toNat) hl (grdOneH N)
    (IntermediateField.fixingSubgroup_isOpen N) _ (fun x hx => hx.1)
    (hC hP p l n g hp hl hpl k₁ L A hs S hCv hGrp O hO hIn N hN gN hgN)

end G
end PadicSections

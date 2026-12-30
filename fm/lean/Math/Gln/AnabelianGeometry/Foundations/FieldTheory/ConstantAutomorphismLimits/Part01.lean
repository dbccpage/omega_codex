import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main

noncomputable section

namespace PadicSections
namespace G

theorem finitely_many_constants_at_level : PadicSections.G.FinitelyManyConstantsAtLevel := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m'
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p :=
    charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : CharP D.Om p := HE.charP_of_evaluation (p := p) (D := D) Fact.out hR.1 hR.2.2.1
  obtain ⟨s, hs⟩ := hR.2.1.2.2.2.2.1 m'
  refine (ConjugationAuxiliaryProofs.algebraicConstantsFinite_holds p D.Om s).subset ?_
  rintro x ⟨hk, hm⟩
  exact ⟨hs ▸ hm, hk⟩

end G
end PadicSections

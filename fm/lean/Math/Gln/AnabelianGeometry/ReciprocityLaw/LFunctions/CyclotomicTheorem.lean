import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Cyclotomic
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
open DeRham

theorem abelianOrCyclotomic (weil : Galois.AbelianIffWeil) (pure : Step.AbelianPure)
    (homology : HomologyIsSum)
    (ring : ∀ (p : ℕ) [Fact p.Prime], ∃ P : DeRhamRing p, FontaineMazur P ∧ ConstituentsAreDeRham P) :
    AbelianOrCyclotomic := by
  refine abelianOrCyclotomic_of layersExist pure weil Weights.fillingsExist filtrationOfWeights
    poincareDuality approximation homology fun p _ => ?_
  obtain ⟨P, fontaineMazur, constituents⟩ := ring p
  have tate := axSenTate p
  have lift := lifting P tate
  exact ⟨tate, P, lift, sumsAreDeRham tate lift constituents,
    limitIsDeRham tate (weightDescent p) lift, filteredIsDeRham tate (weightDescent p) lift,
    subquotientsAreDeRham P tate lift, fontaineMazur⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions

import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.AxSenTate
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Descent
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Lifting
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Limit
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Filtered
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Subquotients
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Sums
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Multiplier
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Duality
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Graph
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Approximation
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham

theorem abelianOfWeights (basis : Step.AbelianOfBasis) (pure : Step.AbelianPure)
    (homology : HomologyIsSum)
    (ring : ∀ (p : ℕ) [Fact p.Prime], ∃ P : DeRhamRing p, FontaineMazur P ∧ ConstituentsAreDeRham P) :
    Step.AbelianOfWeights := by
  refine abelianOfWeights_of layersExist basis Weights.fillingsExist filtrationOfWeights
    poincareDuality approximation homology fun p _ _ => ?_
  obtain ⟨P, fontaineMazur, constituents⟩ := ring p
  have tate := axSenTate p
  have lift := lifting P tate
  exact ⟨P, sumsAreDeRham tate lift constituents, limitIsDeRham tate (weightDescent p) lift,
    filteredIsDeRham tate (weightDescent p) lift,
    abelianOfDeRham tate lift fontaineMazur (subquotientsAreDeRham P tate lift) pure⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham

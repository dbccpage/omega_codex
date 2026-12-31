import Gln.AnabelianGeometry.Foundations.Assembly.WeakChebotarevDischarged.FromOneHypothesis
import Gln.AnabelianGeometry.Foundations.Assembly.PlacesAndCharacters.Main

namespace PadicSections

theorem e0 : G.E0 := G.e0_of_open G.blockM_holds G.blockT_holds G.local_block_holds

theorem e0_noCheb : G.LocalFieldExtensionStatement → G.UnramifiedRankTwoRepExists → G.FiniteFieldElementStatement →
    ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
    ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
      B.IsFunField ka K → ∀ D : G.HE.Datum K, G.HE.DensityEvaluationRootConditions p l D → G.HE.HasStableValuationRing D ∨ G.HE.DegreeCondition p l D :=
  G.e0_noCheb_of_open G.blockM_holds G.blockT_holds G.local_block_holds

end PadicSections

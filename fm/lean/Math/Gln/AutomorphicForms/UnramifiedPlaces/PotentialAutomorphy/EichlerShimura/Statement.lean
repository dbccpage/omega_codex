import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.EigenformChoices
import Gln.GaussianModel.FormsAsCovers.Period.Main

namespace UnramifiedPlaces.PotentialAutomorphy
open Grand FormsAsCovers.Graph FormsAsCovers.Close Filter NumberField
open FormsAsCovers.Summit FormsAsCovers.Summit.Main

def St_empty : Prop := ∀ (G : FormsAsCovers.Summit.Main.Given) (U : FormsAsCovers.Summit.Main.Universe G), (∀ (C : LieCover U.Λ) (f : _ → ℝ),
    (FormsAsCovers.Period.recurrence G.α (G.bad.eventually_cofinite_notMem.mono G.ramanujan)).Holds (C.q ∘ U.Fr) f → f = 0) →
  ¬FormsAsCovers.Close.Persists fun 𝔭 => (∑ i, G.α 𝔭 i).re ^ 2

end UnramifiedPlaces.PotentialAutomorphy

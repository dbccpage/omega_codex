import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.Statements.GenusZeroDecomposition

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open B HR

def DecompositionLeFrobeniusInertia : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → B.IsFunField ka K → ∀ (u : ValuationSubring (HE.Cl K)) (d : ℕ) (F : HE.GK K),
    u ≠ ⊤ → HE.DegIs p u d → HE.Fr p F u d → ∀ g : HE.GK K, HE.act g u = u →
    g ∈ closure ((Subgroup.closure (insert F {i | HE.InertAt i u}) : Subgroup (HE.GK K)) :
      Set (HE.GK K))

end FamCut
end G
end PadicSections

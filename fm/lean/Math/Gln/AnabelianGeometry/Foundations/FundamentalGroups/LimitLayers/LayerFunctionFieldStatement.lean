import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

def LayerIsFunctionFieldCharP : Prop :=
  ∀ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (p l : ℕ) (S : Set (HPlace K F)),
    p.Prime → CharP K p → IsAlgClosed K → IsFunField K F → IsAlgClosed E → Algebra.IsAlgebraic F E →
    l.Prime → (l : K) ≠ 0 → S.Finite → ∀ j : ℕ,
    letI : Algebra K (FrattiniLayerField K F E l j S) := ((algebraMap F (FrattiniLayerField K F E l j S)).comp (algebraMap K F)).toAlgebra
    IsFunField K (FrattiniLayerField K F E l j S)

end UltralimitFunctionField
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.LayerFunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

def LayerIsFunctionFieldAlgFinite : Prop :=
  ∀ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ) (S : Set (HPlace K F)),
    V.IsAlgebraicOverFiniteField K → IsAlgClosed K → IsFunField K F → IsAlgClosed E → Algebra.IsAlgebraic F E →
    l.Prime → (l : K) ≠ 0 → S.Finite → ∀ j : ℕ,
    letI : Algebra K (FrattiniLayerField K F E l j S) := ((algebraMap F (FrattiniLayerField K F E l j S)).comp (algebraMap K F)).toAlgebra
    IsFunField K (FrattiniLayerField K F E l j S)

theorem layer_isFunctionField_of_algebraic_over_finite : LayerIsFunctionFieldAlgFinite := by
  intro K F E _ _ _ _ _ l S hCI hK hF hE hAlg hl hl0 hS j
  have := hK
  obtain ⟨⟨g, hg⟩, -⟩ := V.CBaseT_base K F hF
  obtain ⟨N, hN⟩ := uniformLayerBounds_holds (g : ℤ) l S.ncard j hl
  exact genRigFun K F (twT K F E l S) hK hF (FrattiniLayerField K F E l j S)
    (hN K F E S hK hF hg hCI hE hAlg hl0 hS le_rfl).1

end UltralimitFunctionField
end G
end PadicSections

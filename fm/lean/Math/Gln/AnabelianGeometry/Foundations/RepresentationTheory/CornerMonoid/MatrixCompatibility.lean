import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.CompatibilityStatements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel

theorem matrixReductionCompatibility_holds : MatrixReductionCompatibility := by
  intro W _ p Sg Sg' M1 M2 hAx S1 S2 s r b1 b2 hb f hf κ
  have hsl := hAx.2.2.2.1
  ext j i
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  set c := (b2 (κ + 1)).repr (f (κ + 1) (b1 (κ + 1) i)) with hc
  have key : f κ (b1 κ i) = ∑ k, red W p κ (c k) • b2 κ k := by
    apply Subtype.ext
    apply Subtype.ext
    rw [← hf κ i]
    conv_lhs => rw [← (b2 (κ + 1)).sum_repr (f (κ + 1) (b1 (κ + 1) i))]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, hsl, hb, ← hc]
  rw [key, Module.Basis.repr_sum_self]

end Hzk
end G
end PadicSections

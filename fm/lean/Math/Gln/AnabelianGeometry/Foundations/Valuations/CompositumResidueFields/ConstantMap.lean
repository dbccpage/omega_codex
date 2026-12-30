import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem val_comp_constantsToCompositum {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) (p n : ℕ) :
    (galoisConstantCompositum K2 k y p n).val.toRingHom.comp (constantsToCompositum K2 k y p n) =
      constantsEmbedding₂ K2 k := by
  ext c
  simp [constantsToCompositum, constantsEmbedding₂]

theorem compositum_val_algebraMap_const {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) (p n : ℕ) (k3 : Type) [Field k3]
    [Algebra k3 (constantExtensionInClosure K2 p n)] (b : k3) :
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    ((algebraMap k3 (galoisConstantCompositum K2 k y p n) b : galoisConstantCompositum K2 k y p n) : Cl K') =
      ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') := by
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  rw [Algebra.algebraMap_eq_smul_one, IntermediateField.coe_smul, IntermediateField.coe_one,
    Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply k3 (constantExtensionInClosure K2 p n) (Cl K'),
    IntermediateField.algebraMap_apply]

end KummerReductionSourceData
end G
end PadicSections

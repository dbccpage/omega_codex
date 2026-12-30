import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.ConstantMap

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem placeOverZeroPoleOrRoot_proof : PlaceOverZeroPoleOrRoot := by
  intro p K' _ K2 k _ _ y _ Q _ n k3 _ _ _ _ Fs hF
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  letI := compositumAlgebra K2 k y p n
  intro v hv
  rcases hv.2 with h | ⟨b, hb, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨algebraMap k3 (galoisConstantCompositum K2 k y p n) b, ?_, h⟩
    apply Subtype.val_injective
    rw [Polynomial.aeval_def]
    have hh := Polynomial.hom_eval₂ Q (constantsToCompositum K2 k y p n)
      (galoisConstantCompositum K2 k y p n).val.toRingHom (algebraMap k3 (galoisConstantCompositum K2 k y p n) b)
    rw [val_comp_constantsToCompositum] at hh
    have e1 : ((galoisConstantCompositum K2 k y p n).val.toRingHom
        (algebraMap k3 (galoisConstantCompositum K2 k y p n) b)) =
        ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') :=
      compositum_val_algebraMap_const K2 k y p n k3 b
    rw [e1, hF b hb] at hh
    exact hh

end KummerReductionSourceData
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.RootsInNormalClosure

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE IntermediateField Polynomial

def inclusionAlgHomClosure {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) :
    letI := (adjoinToClosure K2 k y).toAlgebra
    K2 →ₐ[adjoin k {y}] Cl K' :=
  letI := (adjoinToClosure K2 k y).toAlgebra
  { K2.val.toRingHom with commutes' := fun _ => rfl }

theorem galoisClosure_le_normalClosure {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2)
    (hsep : Algebra.IsSeparable (adjoin k {y}) K2) :
    letI := (adjoinToClosure K2 k y).toAlgebra
    (galoisClosureOverAdjoin K2 k y : Set (Cl K')) ⊆
      (normalClosure (adjoin k {y}) K2 (Cl K') : Set (Cl K')) := by
  let := (adjoinToClosure K2 k y).toAlgebra
  have hK2 : ∀ z : K2, (z : Cl K') ∈ normalClosure (adjoin k {y}) K2 (Cl K') := fun z =>
    (inclusionAlgHomClosure K2 k y).fieldRange_le_normalClosure ⟨z, rfl⟩
  intro z hz
  have hz' : z ∈ (galoisClosureOverAdjoin K2 k y).toSubfield := hz
  rw [galoisClosureOverAdjoin, IntermediateField.adjoin_toSubfield] at hz'
  refine (Subfield.closure_le (t := (normalClosure (adjoin k {y}) K2 (Cl K')).toSubfield)).2
    ?_ hz'
  rintro w (⟨a, rfl⟩ | hw)
  · exact hK2 (algebraMap K' K2 a)
  · exact minpolyRootsSet_subset_normalClosure K2 k y hsep hw

end KummerReductionSourceData
end G
end PadicSections

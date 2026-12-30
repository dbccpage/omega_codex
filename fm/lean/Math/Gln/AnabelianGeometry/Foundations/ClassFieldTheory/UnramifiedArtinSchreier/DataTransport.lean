import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.GaloisAction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.FrobeniusPowerData
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.CompositumFunctionField
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Frobenius
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

theorem coe_constClosureAut_symm (p : ℕ) (g : GK K) (x : constantExtensionSubfield p K) :
    (((constClosureAut p g).symm x : constantExtensionSubfield p K) : Cl K) = g.symm (x : Cl K) := rfl

theorem constClosureAut_symm_preserves_constants (p : ℕ) (g : GK K) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    B.KeepsK (K := ClosureConstantField (K := K) p) (constClosureAut p g).symm := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  intro c
  refine ⟨⟨g.symm (c : Cl K), map_mem_closureConstantField g.symm c.2⟩, ?_⟩
  apply Subtype.ext
  rw [coe_constClosureAut_symm, coe_algebraMap_closureConstantField, coe_algebraMap_closureConstantField]

def constClosureKAut (p : ℕ) (g : GK K) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) :=
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  ⟨constClosureAut p g, galois_preserves_closureConstantField p g, constClosureAut_symm_preserves_constants p g⟩

theorem constClosureAut_tr {L1 L2 : Subfield (Cl K)} (p : ℕ) (h : L1 = L2) (h1 : ClosureConstantField (K := K) p ≤ L1)
    (h2 : ClosureConstantField (K := K) p ≤ L2)
    (H : @B.IsFunField (ClosureConstantField (K := K) p) L2 _ _ (SubfieldInclusionAlgebra h2)) :
    @B.IsFunField (ClosureConstantField (K := K) p) L1 _ _ (SubfieldInclusionAlgebra h1) := by
  subst h; exact H

theorem constantExtensionSubfield_eq_compositum (p : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] :
    constantExtensionSubfield p K = (ConstantFieldCompositum₃ ka K).toSubfield := by
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro y (⟨a, rfl⟩ | hy)
    · exact (ConstantFieldCompositum₃ ka K).algebraMap_mem a
    · exact closureConstantField_compositum_second p ka hy
  · exact functionFieldOverConstants_kkL p ka (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) (fun a => constantExtensionSubfield_K a)

end FunctionFieldLFunctionRoots
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.CompositumField

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

theorem galois_mem_constantExtensionSubfield (p : ℕ) (g : GK K) {x : Cl K} (hx : x ∈ constantExtensionSubfield p K) : g x ∈ constantExtensionSubfield p K := by
  have : constantExtensionSubfield p K ≤ (constantExtensionSubfield p K).comap (g : Cl K →+* Cl K) := by
    refine Subfield.closure_le.2 ?_
    rintro y (⟨a, rfl⟩ | hy)
    · change g (algebraMap K (Cl K) a) ∈ constantExtensionSubfield p K
      rw [AlgEquiv.commutes]; exact constantExtensionSubfield_K a
    · exact constantExtensionSubfield_k p K (map_mem_closureConstantField g hy)
  exact this hx

def constClosureAut (p : ℕ) (g : GK K) : constantExtensionSubfield p K ≃+* constantExtensionSubfield p K where
  toFun x := ⟨g (x : Cl K), galois_mem_constantExtensionSubfield p g x.2⟩
  invFun x := ⟨g.symm (x : Cl K), galois_mem_constantExtensionSubfield p g.symm x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : Cl K))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : Cl K))
  map_mul' x y := Subtype.ext (map_mul g (x : Cl K) (y : Cl K))
  map_add' x y := Subtype.ext (map_add g (x : Cl K) (y : Cl K))

theorem constClosureAut_coe (p : ℕ) (g : GK K) (x : constantExtensionSubfield p K) :
    ((constClosureAut p g x : constantExtensionSubfield p K) : Cl K) = g (x : Cl K) := rfl

theorem coe_algebraMap_closureConstantField (p : ℕ) (c : ClosureConstantField (K := K) p) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    ((algebraMap (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) c : constantExtensionSubfield p K) : Cl K) = (c : Cl K) :=
  inducedFrobeniusAut_alg (constantExtensionSubfield_k p K) c

theorem galois_preserves_closureConstantField (p : ℕ) (g : GK K) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    B.KeepsK (K := ClosureConstantField (K := K) p) (constClosureAut p g) := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  intro c
  refine ⟨⟨g (c : Cl K), map_mem_closureConstantField g c.2⟩, ?_⟩
  apply Subtype.ext
  rw [constClosureAut_coe, coe_algebraMap_closureConstantField, coe_algebraMap_closureConstantField]

end FunctionFieldLFunctionRoots
end G
end PadicSections

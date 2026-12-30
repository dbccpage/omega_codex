import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.TransportStatements

namespace PadicSections
namespace G

section GeoA
variable {p : ℕ} {E A : Type} [Field E] [Field A] [Algebra E A]

def FixedFieldOfAut (g : GaloisClosureAutGroup E A) : IntermediateField E A where
  carrier := {a | g a = a}
  mul_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  one_mem' := by simp
  add_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  zero_mem' := by simp
  algebraMap_mem' := fun c => g.commutes c
  inv_mem' := by intro a ha; simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem fixedFieldOfAut_mem {g : GaloisClosureAutGroup E A} {a : A} : a ∈ FixedFieldOfAut g ↔ g a = a := Iff.rfl

variable (p E A)

def FullConstantFieldExtension : IntermediateField E A := IntermediateField.adjoin E {a | IsFrobeniusPeriodicConstant p A a}

variable {p E A}

theorem fullConstantFieldExtension_fix {g : GaloisClosureAutGroup E A} (hg : g ∈ GeometricAutSubgroup p E A) :
    ∀ a ∈ FullConstantFieldExtension p E A, g a = a := by
  have : FullConstantFieldExtension p E A ≤ FixedFieldOfAut g :=
    (IntermediateField.adjoin_le_iff).2 (fun a ha => hg a ha)
  exact fun a ha => this ha

def GeomAutOverConstants (g : GaloisClosureAutGroup E A) (hg : g ∈ GeometricAutSubgroup p E A) : A ≃ₐ[FullConstantFieldExtension p E A] A :=
  { g.toRingEquiv with commutes' := fun c => fullConstantFieldExtension_fix hg c c.2 }

theorem geomAutOverConstants_apply (g : GaloisClosureAutGroup E A) (hg : g ∈ GeometricAutSubgroup p E A) (a : A) :
    GeomAutOverConstants g hg a = g a := rfl

def GeomAutOverConstantsHom : GeometricAutSubgroup p E A →* (A ≃ₐ[FullConstantFieldExtension p E A] A) where
  toFun g := GeomAutOverConstants g.1 g.2
  map_one' := by ext a; rfl
  map_mul' := by intro g h; ext a; rfl

theorem geomAutOverConstantsHom_apply (g : GeometricAutSubgroup p E A) (a : A) : GeomAutOverConstantsHom g a = (g : GaloisClosureAutGroup E A) a :=
  rfl

end GeoA

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves

noncomputable section

namespace PadicSections
namespace G

def closureConstantSubfield (ka K : Type) [Finite ka] [Field K] : Subfield (AlgebraicClosure K) :=
  Subfield.closure (constSet ka (AlgebraicClosure K))

abbrev proLGeometricGroup (ka K : Type) [Finite ka] [Field K] (l : ℕ) : Type :=
  proL ka K l ≃ₐ[ConstantFieldCompositum₃ ka K] proL ka K l

def proLLayerConstants {ka K : Type} [Finite ka] [Field K] {l : ℕ}
    (F : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l)) : Subfield F :=
  (closureConstantSubfield ka K).comap (((proL ka K l).val.toRingHom).comp F.val.toRingHom)

def proLInertiaGroups (ka K : Type) [Finite ka] [Field K] (l : ℕ) : Set (Set (proLGeometricGroup ka K l)) :=
  {I | ∃ W : ValuationSubring (proL ka K l), W ≠ ⊤ ∧ I = inertiaSet (ConstantFieldCompositum₃ ka K) (proL ka K l) W}

def proLPreservesInertia {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}
    (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) : Prop :=
  ∀ I : Set (proLGeometricGroup ka₂ K₂ l), I ∈ proLInertiaGroups ka₂ K₂ l ↔ al '' I ∈ proLInertiaGroups ka₁ K₁ l

def proLPreservesGenusTorsion {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] (p : ℕ)
    {l : ℕ} (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) : Prop :=
  ∀ H : Subgroup (proLGeometricGroup ka₂ K₂ l), IsOpen (H : Set (proLGeometricGroup ka₂ K₂ l)) →
    (∀ g : ℤ, B.IsGenus (proLLayerConstants (IntermediateField.fixedField H)) (IntermediateField.fixedField H) g ↔
      B.IsGenus (proLLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) g) ∧
    Nat.card (B.Pic0Tors (proLLayerConstants (IntermediateField.fixedField H))
        (IntermediateField.fixedField H) p) =
      Nat.card (B.Pic0Tors (proLLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) p) ∧
    Nat.card (B.Pic0Tors (proLLayerConstants (IntermediateField.fixedField H))
        (IntermediateField.fixedField H) l) =
      Nat.card (B.Pic0Tors (proLLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) l)

end G
end PadicSections

end

import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

namespace PadicSections
namespace G

abbrev geometricProLGaloisGroup (ka K : Type) [Finite ka] [Field K] (l : ℕ) : Type :=
  proL ka K l ≃ₐ[ConstantFieldCompositum₃ ka K] proL ka K l

def geometricProLInertiaGroups (ka K : Type) [Finite ka] [Field K] (l : ℕ) : Set (Set (geometricProLGaloisGroup ka K l)) :=
  {I | ∃ W : ValuationSubring (proL ka K l), W ≠ ⊤ ∧
    I = {σ | (∀ a, σ a ∈ W ↔ a ∈ W) ∧ ∀ a, a ∈ W → W.valuation (σ a - a) < 1}}

noncomputable def glCst (ka K : Type) [Finite ka] [Field K] : Subfield (AlgebraicClosure K) :=
  Subfield.closure (constSet ka (AlgebraicClosure K))

theorem glCst_le (ka K : Type) [Finite ka] [Field K] :
    glCst ka K ≤ (ConstantFieldCompositum₃ ka K).toSubfield :=
  Subfield.closure_le.2 (IntermediateField.subset_adjoin K _)

noncomputable def glCstTo (ka K : Type) [Finite ka] [Field K] (l : ℕ)
    (E : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l)) : glCst ka K →+* E :=
  (algebraMap (ConstantFieldCompositum₃ ka K) E).comp (Subfield.inclusion (glCst_le ka K))

noncomputable def glPicN (ka K : Type) [Finite ka] [Field K] (l : ℕ)
    (E : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l)) (n : ℕ) : ℕ :=
  letI := (glCstTo ka K l E).toAlgebra
  Nat.card (B.Pic0Tors (glCst ka K) E n)

noncomputable def glPartner {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}
    (al : geometricProLGaloisGroup ka₂ K₂ l ≃* geometricProLGaloisGroup ka₁ K₁ l) (E : IntermediateField (ConstantFieldCompositum₃ ka₂ K₂) (proL ka₂ K₂ l)) :
    IntermediateField (ConstantFieldCompositum₃ ka₁ K₁) (proL ka₁ K₁ l) :=
  IntermediateField.fixedField (E.fixingSubgroup.map al.toMonoidHom)

end G
end PadicSections

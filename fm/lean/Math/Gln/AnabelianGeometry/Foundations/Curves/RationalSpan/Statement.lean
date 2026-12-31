import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def RiemannRochSpaceSpannedOver : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (D : C.Dv), (∀ V ∈ D.support, C.IsRationalPointOver L V) →
    B.LSp D = Submodule.span Ω ((B.LSp D : Set C.F) ∩ C.FunctionSubfieldOver L)

def ExpansionCoefficientsRational : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (V : C.CurvePlace₂) (t f : C.F) (j : ℤ), C.IsRationalPointOver L V → t ∈ C.FunctionSubfieldOver L →
    B.IsUnif V t → f ∈ C.FunctionSubfieldOver L → C.cf V t j f ∈ L

def FieldOfDefinitionClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (D : C.Dv), (∀ V ∈ D.support, C.IsRationalPointOver L V) →
    D ∈ B.DegreeZeroDivisors Ω C.F → C.fl D ≤ L

theorem rationalSpanStatement_of_riemannRochSpaceSpannedOver (hA : RiemannRochSpaceSpannedOver) (hB : ExpansionCoefficientsRational) (hC : FieldOfDefinitionClause) : RationalSpanStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC0 L D hD
  exact ⟨hA p K k Ω hp hU C hC0 L D hD,
    fun V t f j hV ht hu hf => hB p K k Ω hp hU C hC0 L V t f j hV ht hu hf,
    hC p K k Ω hp hU C hC0 L D hD⟩

end PadicSections.G.ThetaVarieties

import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PointFieldComparison

def Lhs {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L0 : IntermediateField K Ω)
    (C₁ C₂ : Cv K Ω) (P₁ V₁ : C₁.CurvePlace₂) (P₂ V₂ : C₂.CurvePlace₂) (φ : C₁.F) : Prop :=
  ∀ s : Sp Ω, s.IsSpecializationOver L0 ∧ PlaceSpecializesTo C₁ L0 s P₁ V₁ ∧ PlaceSpecializesTo C₂ L0 s P₂ V₂ → C₁.vl P₁ φ ∈ s.w

def Rhs {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L0 : IntermediateField K Ω)
    (C₁ C₂ : Cv K Ω) (V₁ : C₁.CurvePlace₂) (P₂ V₂ : C₂.CurvePlace₂) (φ : C₁.F) : Prop :=
  ∀ (s : Sp Ω) (u : ValuationSubring C₁.F) (rd : u →+* C₁.F) (rp : C₁.CurvePlace₂ → C₁.CurvePlace₂), s.IsSpecializationOver L0 →
    C₁.IsCurveReductionAlong L0 s u rd rp → PlaceSpecializesTo C₂ L0 s P₂ V₂ → φ ∈ u ∧ ∀ x, rp x = V₁ → φ ∈ x.1

def PointFieldMonotoneStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel →
  ∀ (P₁ V₁ : C₁.CurvePlace₂) (P₂ V₂ : C₂.CurvePlace₂), G2 C₁ C₂ (k0 K k Ω) P₁ P₂ → C₁.IsRationalPointOver (k0 K k Ω) V₁ →
    C₂.IsRationalPointOver (k0 K k Ω) V₂ → ∀ φ ∈ C₁.FunctionSubfieldOver (C₂.ptF (k0 K k Ω) P₂),
    Lhs (k0 K k Ω) C₁ C₂ P₁ V₁ P₂ V₂ φ → Rhs (k0 K k Ω) C₁ C₂ V₁ P₂ V₂ φ

def One : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel →
  ∀ (P₁ V₁ : C₁.CurvePlace₂) (P₂ V₂ : C₂.CurvePlace₂), G2 C₁ C₂ (k0 K k Ω) P₁ P₂ → C₁.IsRationalPointOver (k0 K k Ω) V₁ →
    C₂.IsRationalPointOver (k0 K k Ω) V₂ → ∀ φ ∈ C₁.FunctionSubfieldOver (C₂.ptF (k0 K k Ω) P₂),
    Lhs (k0 K k Ω) C₁ C₂ P₁ V₁ P₂ V₂ φ → Rhs (k0 K k Ω) C₁ C₂ V₁ P₂ V₂ φ →
    ∃ c ∈ k0 K k Ω, ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ PlaceSpecializesTo C₁ (k0 K k Ω) s P₁ V₁ ∧
      PlaceSpecializesTo C₂ (k0 K k Ω) s P₂ V₂ → s.SpecializesTo₂ (C₁.vl P₁ φ) c

theorem functionsOver_mono₄ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (h : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' := by
  unfold Cv.FunctionSubfieldOver
  apply Subfield.closure_mono
  rintro x (hx | ⟨a, ha, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨a, h ha, rfl⟩

theorem le_pointField₃ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (V : C.CurvePlace₂) : L ≤ C.ptF L V := by
  intro a ha
  exact IntermediateField.subset_adjoin K _ (Or.inl ha)

end PointFieldComparison

end PadicSections.G.Mv

import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

abbrev TensorFunctionField (C₁ C₂ : Cv K Ω) : Type := TensorProduct Ω C₁.F C₂.F

def StableCartierImage (p : ℕ) {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (D : C.Dv) : Set C.F :=
  {x | ∀ e : ℕ, ∃ x' ∈ Δ.FormsWithBoundedPoles (p ^ e • D), (Δ.CartierOperator p)^[e] x' = x}

def TensorGaloisAction (C₁ C₂ : Cv K Ω) (σ : Ω ≃ₐ[K] Ω) : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂ :=
  if hh : ∃ c : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂, ∀ (x : C₁.F) (x' : C₂.F),
      c (x ⊗ₜ[Ω] x') = (C₁.lift σ).σ x ⊗ₜ[Ω] (C₂.lift σ).σ x' then Classical.choose hh else 0

def IsNonHyperellipticGenusGeThree (C : Cv K Ω) : Prop := 3 ≤ C.g ∧ ∀ D : C.Dv, D.deg = 2 → C.ℓ D ≤ 1

def G2 (C₁ C₂ : Cv K Ω) (L : IntermediateField K Ω) (P₁ : C₁.CurvePlace₂) (P₂ : C₂.CurvePlace₂) : Prop :=
  C₂.IsGenericPointOver L P₂ ∧ C₁.IsGenericPointOver (C₂.ptF L P₂) P₁

def SumMapGenericallyInjective (C₁ C₂ : Cv K Ω) (L : IntermediateField K Ω) (T : ThetaVarietyData K Ω) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ (P₁ V₁ : C₁.CurvePlace₂) (P₂ V₂ : C₂.CurvePlace₂), G2 C₁ C₂ L P₁ P₂ →
    n • (π₁ P₁ + π₂ P₂) = n • (π₁ V₁ + π₂ V₂) → V₁ = P₁ ∧ V₂ = P₂

def HasFiniteMultipleSumFibres (C₁ C₂ : Cv K Ω) (T : ThetaVarietyData K Ω) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ x : ZarhinThetaJacobians.ThetaQuotientGroup T, {V : C₁.CurvePlace₂ × C₂.CurvePlace₂ | n • (π₁ V.1 + π₂ V.2) = x}.Finite

def Find (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π₁ π₂ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ x : ZarhinThetaJacobians.ThetaQuotientGroup T, {V : C.CurvePlace₂ × C.CurvePlace₂ | V.1 ≠ V.2 ∧ n • (π₁ V.1 + π₂ V.2) = x}.Finite

variable {C₁ C₂ : Cv K Ω}

def TensorDifferentials (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (D : C₁.Dv × C₂.Dv) : Submodule Ω (TensorFunctionField C₁ C₂) :=
  Submodule.span Ω {t | ∃ x ∈ Δ₁.FormsWithBoundedPoles D.1, ∃ x' ∈ Δ₂.FormsWithBoundedPoles D.2, t = x ⊗ₜ[Ω] x'}

def C2 (p : ℕ) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂ :=
  if hh : ∃ c : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂, ∀ (x : C₁.F) (x' : C₂.F),
      c (x ⊗ₜ[Ω] x') = Δ₁.CartierOperator p x ⊗ₜ[Ω] Δ₂.CartierOperator p x' then Classical.choose hh else 0

def StableTensorDifferentials (p : ℕ) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (D : C₁.Dv × C₂.Dv) : Set (TensorFunctionField C₁ C₂) :=
  {t | ∀ e : ℕ, ∃ t' ∈ TensorDifferentials Δ₁ Δ₂ (p ^ e • D), (C2 p Δ₁ Δ₂)^[e] t' = t}

def K2 (T : ThetaVarietyData K Ω) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C₁.Dv × C₂.Dv) :
    Prop :=
  HasThetaPullbackDatum C₁ T π₁ a D.1 ∧ HasThetaPullbackDatum C₂ T π₂ a D.2

def Fam (p h : ℕ) (L0 : IntermediateField K Ω) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (T : ThetaVarietyData K Ω)
    (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) :
    Prop :=
  ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h L0 a → K2 T π₁ π₂ a D →
    U a D ≤ TensorDifferentials Δ₁ Δ₂ D ∧ (∀ y ∈ T.Λ, U (a + y) D = U a D) ∧
    (∀ (f : C₁.F) (f' : C₂.F) (E : C₁.Dv × C₂.Dv), f ≠ 0 → f' ≠ 0 → B.IsDivOf Ω C₁.F f E.1 →
      B.IsDivOf Ω C₂.F f' E.2 → ∀ t ∈ U a D, (f ⊗ₜ[Ω] f') * t ∈ U a (D - E)) ∧
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L0, σ c = c) → ∀ t ∈ U a D,
      TensorGaloisAction C₁ C₂ σ t ∈ U (σ • a) (C₁.gs σ D.1, C₂.gs σ D.2)) ∧
    ∀ t ∈ U (p • a) (p • D), C2 p Δ₁ Δ₂ t ∈ U a D

def DichotomyFirstCase (p : ℕ) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (T : ThetaVarietyData K Ω)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (a : T.M) (D : C₁.Dv × C₂.Dv) : Prop :=
  ∃ e : ℕ, ∀ t ∈ U (p ^ e • a) (p ^ e • D), (C2 p Δ₁ Δ₂)^[e] t = 0

def SubspaceFamilyDichotomy (p h : ℕ) (L0 : IntermediateField K Ω) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (T : ThetaVarietyData K Ω)
    (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) :
    Prop :=
  ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h L0 a → K2 T π₁ π₂ a D →
    DichotomyFirstCase p Δ₁ Δ₂ T U a D ∨ StableTensorDifferentials p Δ₁ Δ₂ D ⊆ U a D

def SectionRatioField₂ (L0 : IntermediateField K Ω) (T : ThetaVarietyData K Ω) (a : T.M) : IntermediateField K Ω :=
  IntermediateField.adjoin K ((L0 : Set Ω) ∪ {x | ∃ (n : ℕ) (A : T.M) (f f' : T.M → Ω), 2 ≤ n ∧
    T.IsFixedOverSubfield L0 A ∧ f ∈ T.Sec L0 n A ∧ f' ∈ T.Sec L0 n A ∧ f' a ≠ 0 ∧ x = f a / f' a})

def Gd (p h : ℕ) (L0 : IntermediateField K Ω) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (T : ThetaVarietyData K Ω)
    (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) :
    Prop :=
  Fam p h L0 Δ₁ Δ₂ T π₁ π₂ U ∧
  ∀ a : T.M, T.Gen h L0 a →
    (∀ D : C₁.Dv × C₂.Dv, K2 T π₁ π₂ a D → U a D ≠ ⊥ ∧ (U a D : Set (TensorFunctionField C₁ C₂)) ⊆ StableTensorDifferentials p Δ₁ Δ₂ D ∧
      ∀ t ∈ U a D, ∃ t' ∈ U (p • a) (p • D), C2 p Δ₁ Δ₂ t' = t) ∧
    ∃ D : C₁.Dv × C₂.Dv, K2 T π₁ π₂ a D ∧ D.1 ∈ RationallySpannedDivisors C₁ (SectionRatioField₂ L0 T a) ∧ D.2 ∈ RationallySpannedDivisors C₂ (SectionRatioField₂ L0 T a) ∧
      U a D = Submodule.span Ω ((U a D : Set (TensorFunctionField C₁ C₂)) ∩
        AddSubgroup.closure {t | ∃ f ∈ C₁.FunctionSubfieldOver (SectionRatioField₂ L0 T a), ∃ f' ∈ C₂.FunctionSubfieldOver (SectionRatioField₂ L0 T a), t = f ⊗ₜ[Ω] f'})

end W

end PadicSections.G.Mv

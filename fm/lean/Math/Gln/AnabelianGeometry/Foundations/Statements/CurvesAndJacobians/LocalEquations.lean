import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def IsLocalEquationFamilyOver (C : Cv K Ω) (L : IntermediateField K Ω) (X : C.Dv) (γ : C.CurvePlace₂ → C.F) : Prop :=
  ∀ V : C.CurvePlace₂, γ V ∈ C.FunctionSubfieldOver L ∧ ∀ τ : C.F, B.IsUnif V τ → V.1.valuation (γ V) = V.1.valuation τ ^ (X V)

namespace CoordinateDerivation₂

variable {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)

def av (δ : C.F → C.F) (x : C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F) (h : C.F) : Ω :=
  ∑ V ∈ X.support, Δ.rs V ((δ (γ V) - Finsupp.single C.inf x V * Δ.dr (γ V)) / γ V * h)

end CoordinateDerivation₂

def LocalEquationExistence₂ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X : C.Dv), X ∈ RationallySpannedDivisors C L → ∃ γ : C.CurvePlace₂ → C.F, IsLocalEquationFamilyOver C L X γ

def LocalEquationTermAdditivity : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (x h : C.F) (X : C.Dv),
    DerOn L.toSubfield D → IsDerivationLiftToFunctions C L D δ → x ∈ C.FunctionSubfieldOver L → Δ.IsPolarPartOfDerivation L δ (Finsupp.single C.inf x) →
    h ∈ Δ.FormsWithBoundedPoles 0 → X ∈ RationallySpannedDivisors C L →
  (∀ γ γ' : C.CurvePlace₂ → C.F, IsLocalEquationFamilyOver C L X γ → IsLocalEquationFamilyOver C L X γ' → Δ.av δ x X γ h = Δ.av δ x X γ' h) ∧
  ∀ (X' : C.Dv) (γ γ' γ₂ : C.CurvePlace₂ → C.F), X' ∈ RationallySpannedDivisors C L → IsLocalEquationFamilyOver C L X γ → IsLocalEquationFamilyOver C L X' γ' →
    IsLocalEquationFamilyOver C L (X + X') γ₂ → Δ.av δ x (X + X') γ₂ h = Δ.av δ x X γ h + Δ.av δ x X' γ' h

def LocalEquationThirdProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (x h : C.F) (X : C.Dv),
    DerOn L.toSubfield D → IsDerivationLiftToFunctions C L D δ → x ∈ C.FunctionSubfieldOver L → Δ.IsPolarPartOfDerivation L δ (Finsupp.single C.inf x) →
    h ∈ Δ.FormsWithBoundedPoles 0 → X ∈ RationallySpannedDivisors C L →
  ∀ f ∈ C.FunctionSubfieldOver L, f ≠ 0 → B.IsDivOf Ω C.F f X → ∀ γ : C.CurvePlace₂ → C.F, IsLocalEquationFamilyOver C L X γ →
    Δ.av δ x X γ h = -Δ.rs C.inf (x * h * Δ.dl f)

def LocalEquationFourthProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (x h : C.F) (X : C.Dv),
    DerOn L.toSubfield D → IsDerivationLiftToFunctions C L D δ → x ∈ C.FunctionSubfieldOver L → Δ.IsPolarPartOfDerivation L δ (Finsupp.single C.inf x) →
    h ∈ Δ.FormsWithBoundedPoles 0 → X ∈ RationallySpannedDivisors C L →
  h ∈ C.FunctionSubfieldOver L → ∀ γ : C.CurvePlace₂ → C.F, IsLocalEquationFamilyOver C L X γ → Δ.av δ x X γ h ∈ L

def LocalEquationProperties : Prop := LocalEquationExistence₂ ∧ LocalEquationTermAdditivity ∧ LocalEquationThirdProperty ∧ LocalEquationFourthProperty

def LocalEquationAuxiliaryA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X : C.Dv) (φ : C.F), X ∈ RationallySpannedDivisors C L → φ ∈ C.FunctionSubfieldOver L →
    (∀ V : C.CurvePlace₂, φ ∉ V.1 → C.IsRationalPointOver L V ∧ V ∉ X.support) →
    ∑ V ∈ X.support, (X V : Ω) * C.vl V φ ∈ L

def LocalEquationAuxiliaryB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F),
    DerOn L.toSubfield D → IsDerivationLiftToFunctions C L D δ → (∀ f ∈ C.F₀, δ f = 0) → X ∈ RationallySpannedDivisors C L →
    X ∈ B.DegreeZeroDivisors Ω C.F → IsLocalEquationFamilyOver C L X γ → (∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.av δ 0 X γ h = 0) →
    ∀ a ∈ C.fl X, D a = 0


section R

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def PhR (p : ℕ) {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (_Δ' : CoordinateDerivation₂ C') (P : C'.CurvePlace₂) (X : C.Dv)
    (ξ : C.CurvePlace₂ →₀ C.F) (ζ : C'.CurvePlace₂ →₀ C'.F) : Prop :=
  (∀ U : C'.CurvePlace₂, ζ U ∈ C'.FunctionSubfieldOver (k0 K k Ω)) ∧ (∀ U ∈ ζ.support, C'.IsRationalPointOver (k0 K k Ω) U) ∧
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
    ∀ (f : C.F) (Df Y' : C.Dv), f ≠ 0 → B.IsDivOf Ω C.F f Df →
      (∀ x ∈ (X + Df - p • Y').support, rp x ∉ ξ.support) →
      Δ.pr ξ (Δ.dl f) - C'.vl P (ζ (rp' P)) ∈ s.w

end R

def LocalEquationAuxiliaryC : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
  ∀ (E : IntermediateField K Ω) (X : C.Dv), X ∈ RationallySpannedDivisors C E → ∀ T : Finset C.CurvePlace₂,
    Infinite (E ⊓ k0 K k Ω : IntermediateField K Ω) →
    ∃ γ ∈ C.FunctionSubfieldOver E, u.valuation γ = 1 ∧ ∀ x : C.CurvePlace₂, rp x ∈ T → ∀ τ : C.F, B.IsUnif x τ →
      x.1.valuation γ = x.1.valuation τ ^ (X x)

def LocalEquationAuxiliaryD : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (V : C.CurvePlace₂) (τ w : C.F) (m c : ℕ), IsSepClosed L → w ∈ C.FunctionSubfieldOver L →
    B.IsUnif V τ → V.1.valuation w = V.1.valuation τ ^ m → 1 ≤ m → m ≤ p ^ c →
    ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → C.vl V f ^ p ^ c ∈ L

end PadicSections.G.Mv

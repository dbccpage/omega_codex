import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.LocalEquations

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section R

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def IsDerivationOnValuesAt (C' : Cv K Ω) (L : IntermediateField K Ω) (P : C'.CurvePlace₂) (δ' : C'.F → C'.F) (D : Ω → Ω) :
    Prop :=
  ∀ f ∈ C'.FunctionSubfieldOver L, D (C'.vl P f) = C'.vl P (δ' f)

variable (k) in
def IsForwardDifferentialMap {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (P : C'.CurvePlace₂) (X : C.Dv)
    (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) : Prop :=
  ∀ (D : Ω → Ω) (δ : C.F → C.F) (γ : C.CurvePlace₂ → C.F), IsDerivationOnValuesAt C' (k0 K k Ω) P Δ'.dr D →
    IsDerivationLiftToFunctions C (C'.ptF (k0 K k Ω) P) D δ → δ Δ.t₀ = 0 → IsLocalEquationFamilyOver C (C'.ptF (k0 K k Ω) P) X γ →
    ∀ h : Δ.FormsWithBoundedPoles 0, (h : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ C'.vl P (A h) = Δ.av δ 0 X γ h

variable (k) in
def IsRationalRepartition (C : Cv K Ω) (ξ : C.CurvePlace₂ →₀ C.F) : Prop :=
  ∀ V : C.CurvePlace₂, ξ V ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ (ξ V ≠ 0 → C.IsRationalPointOver (k0 K k Ω) V)

variable (k) in
def IsBackwardDifferentialMap (p : ℕ) {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (P : C'.CurvePlace₂) (X : C.Dv)
    (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0) : Prop :=
  ∀ (ξ : C.CurvePlace₂ →₀ C.F) (ζ : C'.CurvePlace₂ →₀ C'.F), IsRationalRepartition k C ξ → PhR k p Δ Δ' P X ξ ζ →
    ∀ η : Δ'.FormsWithBoundedPoles 0, Δ'.pr ζ η = Δ.pr ξ (B η)

variable (k) in
def IsPointFieldDegreeZeroDivisor (C : Cv K Ω) {C' : Cv K Ω} (P : C'.CurvePlace₂) (X : C.Dv) : Prop :=
  X ∈ RationallySpannedDivisors C (C'.ptF (k0 K k Ω) P) ∧ X ∈ B.DegreeZeroDivisors Ω C.F

end R

def SrA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X → ∃! A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0, IsForwardDifferentialMap k Δ Δ' P X A

def SrP : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F), IsPointFieldDegreeZeroDivisor k C P X → IsRationalRepartition k C ξ →
    ∃ ζ : C'.CurvePlace₂ →₀ C'.F, PhR k p Δ Δ' P X ξ ζ

def SrB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X → ∃! B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0, IsBackwardDifferentialMap k p Δ Δ' P X B

def SrD : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X X' : C.Dv) (A A' : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B B' : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    IsPointFieldDegreeZeroDivisor k C P X → IsPointFieldDegreeZeroDivisor k C P X' → IsForwardDifferentialMap k Δ Δ' P X A → IsBackwardDifferentialMap k p Δ Δ' P X B →
    IsForwardDifferentialMap k Δ Δ' P X' A' → IsBackwardDifferentialMap k p Δ Δ' P X' B' →
    IsForwardDifferentialMap k Δ Δ' P (X + X') (A + A') ∧ IsBackwardDifferentialMap k p Δ Δ' P (X + X') (B + B') ∧
      (C.fl X ≤ k0 K k Ω → A = 0 ∧ B = 0)

def SrE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    IsPointFieldDegreeZeroDivisor k C P X → IsForwardDifferentialMap k Δ Δ' P X A → IsBackwardDifferentialMap k p Δ Δ' P X B →
    (∀ h h' : Δ.FormsWithBoundedPoles 0, (h' : C.F) = Δ.CartierOperator p h → ((A h' : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.CartierOperator p (A h)) ∧
    ∀ η η' : Δ'.FormsWithBoundedPoles 0, (η' : C'.F) = Δ'.CartierOperator p η → ((B η' : Δ.FormsWithBoundedPoles 0) : C.F) = Δ.CartierOperator p (B η)

def RepartitionIdentity : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K → ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0)
    (D : Ω → Ω) (ks : C.F → Ω) (ks' : C'.F → Ω),
    IsPointFieldDegreeZeroDivisor k C P X → X ∈ RationallySpannedDivisors C (C'.ptF ⊥ P) → DerOn (⊥ : IntermediateField K Ω).toSubfield D →
    Δ.IsKodairaSpencerMap ⊥ D ks → Δ'.IsKodairaSpencerMap ⊥ D ks' → IsForwardDifferentialMap k Δ Δ' P X A → IsBackwardDifferentialMap k p Δ Δ' P X B →
    ∀ (h : Δ.FormsWithBoundedPoles 0) (η : Δ'.FormsWithBoundedPoles 0), ks' ((A h : C'.F) * η) = -ks ((h : C.F) * (B η : C.F))

def Chw : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K → ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X →
    (∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
      (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
      rp' P = C'.inf → Finsupp.mapDomain rp X ∈ B.Prin Ω C.F) →
    C.fl X ≤ C'.ptF ⊥ P

end PadicSections.G.Mv

import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def TwoFormFamilyDefs.Hyp (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] (p h : ℕ)
    (T : ThetaVarietyData K Ω) {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω) : Prop :=
  p.Prime ∧ IsUniversalDomain p K k Ω ∧ T.IsThetaVariety p k h ∧ T8 T p h (k0 K k Ω) ∧ TorsionZeroCountBound T p h (k0 K k Ω) ∧
  C.IsCurveModelWithThetaCharacteristic ∧ IsNonHyperellipticGenusGeThree C ∧ Mor k C T π ∧ SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) ∧ Find C T π (-π) ∧
  C'.IsCurveModelWithThetaCharacteristic ∧ IsNonHyperellipticGenusGeThree C' ∧ Mor k C' T π' ∧ SumMapGenericallyInjective C' C' (k0 K k Ω) T π' (-π') ∧ Find C' T π' (-π') ∧
  IsNonzeroBicanonicalFunctional k Δ ks ∧ IsNonzeroBicanonicalFunctional k Δ' ks' ∧ OrG k p h Δ T π ∧ PrD k p Δ Δ' T π π' ks ks'

def TwoFormFamilyDefs.SpG (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] (p h : ℕ)
    (T : ThetaVarietyData K Ω) {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (E : ℕ) : Prop :=
  ∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T π a D →
    ∀ t ∈ StableTensorDifferentials p Δ Δ (p ^ E • D, -(p ^ E • D)),
      (∀ e ≤ E, ks (LinearMap.mul' Ω C.F ((C2 p Δ Δ)^[e] t)) = 0) → t = 0

def TwoFormFamilyDefs.PS (p : ℕ) {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (ks : C.F → Ω) (ks' : C'.F → Ω)
    (E : ℕ) (D : C.Dv) (D' : C'.Dv) (Bm : Δ'.FormsWithBoundedPoles (-(p ^ E • D')) →ₗ[Ω] C.F) : Prop :=
  ∃ (A : Δ.FormsWithBoundedPoles (p ^ E • D) →ₗ[Ω] C'.F) (c : ℕ), IsCompatibleDifferentialMapPair p Δ Δ' ks ks' E c D D' A Bm ∧
    IteratedCartierImage p Δ' c (p ^ E • D') = StableCartierImage p Δ' (p ^ E • D') ∧
    IteratedCartierImage p Δ' c (-(p ^ E • D')) = StableCartierImage p Δ' (-(p ^ E • D'))

def TwoFormFamilyDefs.W (p : ℕ) {C C' : Cv K Ω} (Δ' : CoordinateDerivation₂ C') (E : ℕ) (D' : C'.Dv)
    (Bm : Δ'.FormsWithBoundedPoles (-(p ^ E • D')) →ₗ[Ω] C.F) : Submodule Ω (TensorFunctionField C' C) :=
  Submodule.span Ω {t | ∃ η η₂ : Δ'.FormsWithBoundedPoles (-(p ^ E • D')), (η : C'.F) ∈ StableCartierImage p Δ' (-(p ^ E • D')) ∧
    (η₂ : C'.F) ∈ StableCartierImage p Δ' (-(p ^ E • D')) ∧ t = (η : C'.F) ⊗ₜ[Ω] Bm η₂ - (η₂ : C'.F) ⊗ₜ[Ω] Bm η}

def TwoFormFamilyDefs.U (p : ℕ) {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω) (E : ℕ) (a : T.M) (D₁ : C'.Dv × C.Dv) :
    Submodule Ω (TensorFunctionField C' C) :=
  ⨅ (D : C.Dv) (D' : C'.Dv) (f' : C'.F) (f : C.F) (Bm : Δ'.FormsWithBoundedPoles (-(p ^ E • D')) →ₗ[Ω] C.F)
    (_ : HasThetaPullbackDatum C T π a D ∧ HasThetaPullbackDatum C' T π' a D' ∧ f' ≠ 0 ∧ f ≠ 0 ∧ B.IsDivOf Ω C'.F f' (D₁.1 + p ^ E • D') ∧
      B.IsDivOf Ω C.F f (D₁.2 + p ^ E • D) ∧ PS p Δ Δ' ks ks' E D D' Bm),
    (W p Δ' E D' Bm).comap (LinearMap.mulLeft Ω (f' ⊗ₜ[Ω] f))

end W

end PadicSections.G.Mv

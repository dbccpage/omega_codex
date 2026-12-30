import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LocalParameters

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def IsRiemannRochSpanningFamily {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (p : ℕ) (Q : Fin C.g → C.CurvePlace₂) (l : Fin C.g × Fin (p - 1) → C.F) :
    Prop :=
  (∀ m, l m ∈ C.FunctionSubfieldOver L ∧ l m ∈ B.LSp (p • C.PlaceSumDivisor₂ Q)) ∧
    ∀ h ∈ B.LSp (p • C.PlaceSumDivisor₂ Q), ∃ (c₀ : Ω) (c : Fin C.g × Fin (p - 1) → Ω),
      h = algebraMap Ω C.F c₀ + ∑ m, c m • l m

def FrobeniusCoeffMatrix {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (p : ℕ)
    (τ : Fin C.g → C.F) (P : Fin C.g → C.CurvePlace₂) (l : Fin C.g × Fin (p - 1) → C.F) :
    Matrix (Fin C.g × Fin (p - 1)) (Fin C.g × Fin (p - 1)) Ω :=
  Matrix.of fun r m => C.vl (P r.1) (FrobeniusBasisCoeff p (τ r.1)
    (l m) ⟨(r.2 : ℕ) + 1, by have := r.2.2; omega⟩ ^ p)

def ExistsRiemannRochSpanningFamily : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∃ l, IsRiemannRochSpanningFamily C (k0 K k Ω) p Q l

def FrobeniusCoeffRegularGeneric : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → ∀ f ∈ B.LSp (p • C.PlaceSumDivisor₂ Q), ∀ (i : Fin C.g) (j : Fin p),
      FrobeniusBasisCoeff p (τ i) f j ∈ (P i).1

def FrobeniusCoeffMatrixInvertible : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → ∀ l, IsRiemannRochSpanningFamily C (k0 K k Ω) p Q l →
      (FrobeniusCoeffMatrix p τ P l).det ≠ 0

end PadicSections.G

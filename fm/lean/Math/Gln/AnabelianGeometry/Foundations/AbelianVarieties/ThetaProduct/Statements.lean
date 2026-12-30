import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.FieldOfPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.ThetaDivisorStabilizer
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.SpecializationOfTheta

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Statements₆

def P5b : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T'.IsThetaVariety p k h' →
    ∀ X, Algebra.trdeg K ((ThetaVarietyData.prod T T').fl X) ≤ ((h + h' : ℕ) : Cardinal)

def P5h : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T'.IsThetaVariety p k h' →
    ∀ X, ∃ L, IsAlgClosedFiniteTrdeg L ∧ (ThetaVarietyData.prod T T').IsFixedOverSubfield L X

def P6c : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T'.IsThetaVariety p k h' →
    ∀ L, IsAlgClosedFiniteTrdeg L → ∃ X, (ThetaVarietyData.prod T T').Gen (h + h') L X

def P6d : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T'.IsThetaVariety p k h' →
    ∀ L, IsAlgClosedFiniteTrdeg L → ∀ X, (ThetaVarietyData.prod T T').Gen (h + h') L X → (ThetaVarietyData.prod T T').ϑ X ≠ 0 ∧ ∀ Y, ∃ s : Sp Ω,
      s.IsSpecializationOver L ∧ (ThetaVarietyData.prod T T').red s X - Y ∈ (ThetaVarietyData.prod T T').Λ ∧
      ((ThetaVarietyData.prod T T').Gen (h + h') L Y → ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ L, σ a = a) ∧ σ • X - Y ∈ (ThetaVarietyData.prod T T').Λ)

def ThetaProductTenthClause : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T'.IsThetaVariety p k h' →
    ∀ L A f, IsAlgClosedFiniteTrdeg L → (ThetaVarietyData.prod T T').IsFixedOverSubfield L A → f ∈ (ThetaVarietyData.prod T T').LevelOneThetaSections L A →
      ∃ a ∈ L, ∀ X, f X = a * (ThetaVarietyData.prod T T').ϑ (X + A)

def ThetaProductTwelfthClause : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T'.IsThetaVariety p k h' →
    ∀ m : ℕ, ¬ p ∣ m → ∀ X, ∀ a ∈ (ThetaVarietyData.prod T T').fl X, IsSeparable ((ThetaVarietyData.prod T T').fl (m • X)) a

def ThetaProductThirteenthClause : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T'.IsThetaVariety p k h' →
    ∃ C : ℕ, ∀ L n A, IsAlgClosedFiniteTrdeg L → (ThetaVarietyData.prod T T').IsFixedOverSubfield L A → 2 ≤ n →
      Module.Finite L (Submodule.span L ((ThetaVarietyData.prod T T').Sec L n A)) ∧
        Module.finrank L (Submodule.span L ((ThetaVarietyData.prod T T').Sec L n A)) ≤ (C * n) ^ (h + h')

theorem glue (b5 : P5b) (b5h : P5h) (b6c : P6c) (b6d : P6d) (b10 : ThetaProductTenthClause) (b12 : ThetaProductTwelfthClause) (b13 : ThetaProductThirteenthClause) : ThetaProductStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT'
  exact
    { o1 := ThetaProductGaloisEquivariance.o1 T T' hT hT'
      o2 := ThetaProductGaloisEquivariance.o2 T T' hT hT'
      o3 := ThetaProductGaloisEquivariance.o3 T T' hT hT'
      o4 := ThetaProductGaloisEquivariance.o4 T T' hT hT'
      o5a := ThetaProductPointFields.o5a T T' hT hT'
      o5b := b5 p K k Ω hp hU h h' T T' hT hT'
      o5c := ThetaProductPointFields.o5c T T' hT hT'
      o5d := ThetaProductPointFields.o5d T T' hT hT'
      o5e := ThetaProductPointFields.o5e T T' hT hT'
      o5f := ThetaProductPointFields.o5f T T' hT hT'
      o5g := ThetaProductPointFields.o5g T T' hT hT'
      o5h := b5h p K k Ω hp hU h h' T T' hT hT'
      o6a := ThetaProductFixedPoints.o6a T T' hT hT'
      o6b := ThetaProductFixedPoints.o6b T T' hT hT'
      o6c := b6c p K k Ω hp hU h h' T T' hT hT'
      o6d := b6d p K k Ω hp hU h h' T T' hT hT'
      o7 := ThetaProductIntegerCombinations.o7 T T' hT hT'
      o8 := ThetaProductFixedPoints.o8 T T' hT hT'
      o9 := ThetaProductFixedPoints.o9 T T' hT hT' hp
      o10 := b10 p K k Ω hp hU h h' T T' hT hT'
      o11 := ThetaProductFixedPoints.o11 T T' hT hT'
      o12 := b12 p K k Ω hp hU h h' T T' hT hT'
      o13 := b13 p K k Ω hp hU h h' T T' hT hT' }

end Statements₆

end PadicSections.G.ThetaVarieties

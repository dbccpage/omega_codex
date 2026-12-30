import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Lifting

noncomputable section
open Classical
namespace PadicSections.G.ThetaVarieties

def LatticeNetProductsRational : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → ∀ (r : ℕ) (X : Fin r → T.M) (ν : (Fin r → ℤ) →₀ ℤ), K2 ν →
    (∀ v ∈ ν.support, T.ϑ (T.intLinearCombination v X) ≠ 0) →
    (ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n) ∈ ⨆ j, T.fl (X j)

def NetProductsFixed : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → ∀ (r : ℕ) (X : Fin r → T.M) (ν : (Fin r → ℤ) →₀ ℤ), K2 ν →
    (∀ v ∈ ν.support, T.ϑ (T.intLinearCombination v X) ≠ 0) →
    ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ ⨆ j, T.fl (X j), σ c = c) →
      σ (ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n) = ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n

def NetProductsMemOfFixed : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → ∀ (r : ℕ) (X : Fin r → T.M) (ν : (Fin r → ℤ) →₀ ℤ), K2 ν →
    (∀ v ∈ ν.support, T.ϑ (T.intLinearCombination v X) ≠ 0) →
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ ⨆ j, T.fl (X j), σ c = c) →
      σ (ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n) = ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n) →
    (ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n) ∈ ⨆ j, T.fl (X j)

theorem latticeNetProductsRational_of (hf : NetProductsFixed) (hi : NetProductsMemOfFixed) : LatticeNetProductsRational := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hT r X ν hν h0
  exact hi p K k Ω hp hU C hC T hT r X ν hν h0 (hf p K k Ω hp hU C hC T hT r X ν hν h0)

theorem thetaNetRationality_of_netProductsRational (h : LatticeNetProductsRational) : J7a := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hT r X
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨Q, hQ, hQv⟩ := quadraticInterpolation_holds Ω (⨆ j, T.fl (X j)).toSubfield r (fun v => T.ϑ (T.intLinearCombination v X))
    (fun ν hν h0 => h p K k Ω hp hU C hC T hT r X ν hν h0)
  exact ⟨Q, hQ, hQv⟩

theorem thetaProductRational_of_fixed_of_mem (hf : NetProductsFixed) (hi : NetProductsMemOfFixed) : J7a :=
  thetaNetRationality_of_netProductsRational (latticeNetProductsRational_of hf hi)

end PadicSections.G.ThetaVarieties

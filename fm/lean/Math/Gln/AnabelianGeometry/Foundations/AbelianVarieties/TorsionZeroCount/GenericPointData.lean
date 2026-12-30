import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.TorsionToValuationRings

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace GenericPointData

def GenericPointJacobianSetup (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (P : C.CurvePlace₂) (τ : Ω) (z : T.M)
    (E₁ : IntermediateField k Ω) : Prop :=
  C.IsJacobianData (k0 K k Ω) T Φ d η i ∧ C.IsGenericPointOver (k0 K k Ω) P ∧ (i z : C.Dv) = C.pnt P - C.pnt C.inf ∧
    E₁ = IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) ∧
    Transcendental k τ ∧ B.IsFunField k E₁ ∧ τ ∈ E₁ ∧ (∀ a ∈ T.fl z, a ∈ E₁) ∧ ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ z

def GenericPointDataExists : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g →
  ∃ Φ d η i P τ z E₁, GenericPointJacobianSetup K k Ω C T Φ d η i P τ z E₁

def NonvanishingAtRoots : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, T.IsThetaVariety p k C.g → ∀ Φ d η i P τ z E₁, GenericPointJacobianSetup K k Ω C T Φ d η i P τ z E₁ →
    ∀ j : ℕ, ¬ p ∣ j → ∀ x : T.M, j ^ 2 • x - z ∈ T.Λ →
      ∀ n : ℕ, 2 ≤ n → n + 2 ≤ j ^ 2 → ∀ A : T.M, T.IsFixedOverSubfield (k0 K k Ω) A →
        ∀ g ∈ T.Sec (k0 K k Ω) n A, g ≠ 0 → g x ≠ 0

def TorsionIndexedPlaces : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, T.IsThetaVariety p k C.g → ∀ Φ d η i P τ z E₁, GenericPointJacobianSetup K k Ω C T Φ d η i P τ z E₁ →
    ∀ j : ℕ, ¬ p ∣ j → ∀ x : T.M, j ^ 2 • x - z ∈ T.Λ →
      ∀ E : IntermediateField k Ω, B.IsFunField k E → τ ∈ E → E₁ ≤ E → (∀ a ∈ T.fl x, a ∈ E) →
      ∃ W : T.TorsionQuotient (j ^ 2) → ValuationSubring E, Function.Injective W ∧
        (∀ t (c : k), algebraMap k E c ∈ W t) ∧
        ∀ n : ℕ, 2 ≤ n → ∀ A : T.M, T.IsFixedOverSubfield (k0 K k Ω) A →
        ∀ g ∈ T.Sec (k0 K k Ω) n A, ∀ g' ∈ T.Sec (k0 K k Ω) n A, ∀ t : T.TorsionQuotient (j ^ 2),
          g ((Quotient.out t : T.TorsionPreimageSubgroup (j ^ 2)) : T.M) = 0 →
          g' ((Quotient.out t : T.TorsionPreimageSubgroup (j ^ 2)) : T.M) ≠ 0 → g' x ≠ 0 →
          ∀ r : E, (r : Ω) = g x / g' x → (W t).valuation r < 1

end GenericPointData

theorem torsion_to_valuationRings_of_generic_point_data (hS : GenericPointData.GenericPointDataExists) (hN : GenericPointData.NonvanishingAtRoots) (hW : GenericPointData.TorsionIndexedPlaces) : TorsionToValuationRings.TorsionToValuationSubrings := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hT
  obtain ⟨Φ, d, η, i, P, τ, z, E₁, hSt⟩ := hS p K k Ω hp hU C hC T hJ hT
  obtain ⟨-, -, -, -, hτ, hE₁, hτE₁, hzE₁, hOv⟩ := id hSt
  refine ⟨τ, z, E₁, hτ, hE₁, hτE₁, hzE₁, hOv, fun j hj x hx => ⟨?_, ?_⟩⟩
  · exact hN p K k Ω hp hU C hC T hT Φ d η i P τ z E₁ hSt j hj x hx
  · exact hW p K k Ω hp hU C hC T hT Φ d η i P τ z E₁ hSt j hj x hx

end PadicSections.G.Mv

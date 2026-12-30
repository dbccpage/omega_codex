import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Vanishing

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def HasNoExactForm {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (p : ℕ)
    (D : C.Dv) : Prop :=
  ∀ f : C.F, Δ.dr f ∈ Δ.FormsWithBoundedPoles (p • D) → Δ.dr f = 0

def IsNonspecialPointFamily {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (Q : Fin C.g → C.CurvePlace₂) : Prop :=
  Function.Injective Q ∧ (∀ j, C.IsRationalPointOver L (Q j)) ∧ C.ℓ (C.PlaceSumDivisor₂ Q) = 1

def ExistsNonspecialPointFamily : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∃ Q, IsNonspecialPointFamily C (k0 K k Ω) Q

def NoExactFormClassInvariant : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ D D' : C.Dv, D - D' ∈ B.Prin Ω C.F → HasNoExactForm Δ p D' → HasNoExactForm Δ p D

def GenericClassRepresentative : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i → T.IsThetaVariety p k C.g →
    ∀ a : T.M, T.Gen C.g (k0 K k Ω) a → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q →
    ∃ P, C.IsIndependentGenericPoints (k0 K k Ω) P ∧ (i a : C.Dv) - (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P) ∈ B.Prin Ω C.F

def NoExactFormGenericPoints : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → HasNoExactForm Δ p (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P)

theorem noExactFormGenericClass_of_genericPoints₂ (hB : ExistsNonspecialPointFamily) (hSh : NoExactFormClassInvariant) (hRep : GenericClassRepresentative)
    (hRay : NoExactFormGenericPoints) : NoExactFormGenericClass := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC Δ T Φ d η i hJd hOK a hGen
  obtain ⟨Q, hQ⟩ := hB p K k Ω hp hUm C hC
  obtain ⟨P, hP, hpr⟩ := hRep p K k Ω hp hUm C hC T Φ d η i hJd hOK a hGen Q hQ
  exact hSh p K k Ω hp hUm C hC Δ _ _ hpr (hRay p K k Ω hp hUm C hC Δ Q hQ P hP)

end PadicSections.G

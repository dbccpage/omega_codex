import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.LinearAlgebraCore

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LinearExtensionWitness : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (B : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a B X₀ r → (∀ i, l (r i) = 0) →
    ∃ (M₀ : Subfield Ω) (A : Submodule M₀ Ω) (Λ : A →ₗ[M₀] Ω) (υ : Ω) (S : Set Ω),
      (∀ c ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}),
          ∃ h : c ∈ A, Λ ⟨c, h⟩ = (l c : Ω)) ∧
      υ ≠ 0 ∧ (∀ s ∈ S, ∃ h : s * υ ∈ A, Λ ⟨s * υ, h⟩ = 0) ∧
      ∀ c ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}),
        c / υ ∈ Submodule.span M₀ S

theorem logDifferentialPTorsion_of_linearExtensionWitness (hW : LinearExtensionWitness) : T8a := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N B X₀ r hd hl c hc
  obtain ⟨M₀, A, Λ, υ, S, hext, hυ, hvan, hspan⟩ := hW p K k Ω hp hU C hC T hJ hOK a hG l N B X₀ r hd hl
  have := eq_zero_of_linear_extension_vanishes_on_span M₀ A Λ υ S
    ((k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p} : IntermediateField K Ω) : Set Ω)
    (fun x => (l x : Ω)) hext hυ hvan hspan c hc
  exact_mod_cast this

end PadicSections.G.Mv

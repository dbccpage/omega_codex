import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.FixedField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.AutomorphismOverLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.RestrictScalars

noncomputable section

namespace PadicSections
namespace G

theorem inv_mul_mul_pow_algEquiv {L A : Type} [Field L] [Field A] [Algebra L A] (σ ρ : A ≃ₐ[L] A) (n : ℕ) :
    (σ⁻¹ * ρ * σ) ^ n = σ⁻¹ * ρ ^ n * σ := by
  have := conj_pow (a := σ⁻¹) (b := ρ) (i := n)
  simpa using this

theorem fixed_normalClosure_of_fixed_conjugates {L A K : Type} [Field L] [Field A] [Algebra L A] [Field K] [Algebra K A]
    [Algebra L K] [Normal L A]
    (hLK : ∀ y : L, algebraMap K A (algebraMap L K y) = algebraMap L A y)
    (E : IntermediateField K A) (ρ : A ≃ₐ[L] A) (h : ∀ σ : A ≃ₐ[L] A, ∀ x ∈ E, ρ (σ x) = σ x) :
    ∀ x ∈ IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A, ρ x = x := by
  have : IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A ≤ algEquivFixedIntermediateField ρ := by
    rw [IntermediateField.normalClosure_def'']
    refine iSup_le fun σ => ?_
    rintro y ⟨x, hx, rfl⟩
    exact h σ x hx
  exact fun x hx => this hx

theorem card_aut_normalClosure_eq_prime_pow {L A K : Type} [Field L] [Field A] [Algebra L A] [Field K] [Algebra K A]
    [Algebra L K] [Normal L A] (l : ℕ) (hl : l.Prime)
    (hLK : ∀ y : L, algebraMap K A (algebraMap L K y) = algebraMap L A y)
    (F : IntermediateField L A) (hF : ∀ x : K, algebraMap K A x ∈ F)
    (E : IntermediateField K A) [FiniteDimensional K E] [IsGalois K E] (a : ℕ)
    (hEa : Module.finrank K E = l ^ a) (C : IntermediateField L A)
    (hFC : ∀ σ : A ≃ₐ[L] A, ∀ x ∈ F, σ x ∈ C)
    (hCfix : ∃ b : ℕ, ∀ ρ : A ≃ₐ[L] A, ∀ x ∈ C, (ρ ^ (l ^ b)) x = x)
    [FiniteDimensional L (IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A)] :
    ∃ n : ℕ, Nat.card (IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A ≃ₐ[L]
      IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A) = l ^ n := by
  obtain ⟨b, hb⟩ := hCfix
  have : Fact l.Prime := ⟨hl⟩
  have hP : IsPGroup l (IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A ≃ₐ[L]
      IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A) := by
    intro τ
    refine ⟨b + a, ?_⟩
    let τt := τ.liftNormal A
    let ρ := τt ^ (l ^ b)
    have hρC : ∀ x ∈ C, ρ x = x := hb τt
    have key : ∀ σ : A ≃ₐ[L] A, ∀ x ∈ E, (ρ ^ (l ^ a)) (σ x) = σ x := by
      intro σ x hx
      let ψ := σ⁻¹ * ρ * σ
      have hψ : ∀ y : K, ψ (algebraMap K A y) = algebraMap K A y := by
        intro y
        show σ.symm (ρ (σ (algebraMap K A y))) = _
        rw [hρC _ (hFC σ _ (hF y))]
        exact σ.symm_apply_apply _
      have h := pow_finrank_apply_eq_self (L := L) E ψ hψ x hx
      rw [hEa, inv_mul_mul_pow_algEquiv] at h
      have h2 : σ.symm ((ρ ^ (l ^ a)) (σ x)) = x := h
      have h3 := congrArg σ h2
      rwa [AlgEquiv.apply_symm_apply] at h3
    have hM := fixed_normalClosure_of_fixed_conjugates hLK E (ρ ^ (l ^ a)) key
    ext x
    rw [coe_pow_apply_eq_liftNormal_pow, pow_add, pow_mul]
    exact hM _ x.2
  exact IsPGroup.iff_card.1 hP

end G
end PadicSections

end

import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralLeibnizRule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
open scoped TensorProduct

variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B] [Algebra O B]
  {G : Type} [CommGroup G] [TopologicalSpace G]

theorem c3_der_split {p : ℕ} [IsFiniteZpModule p G] (y : Tay E B R) [IsLocalHom y.pt] {a a₁ a₂ : MC.𝔸 B G}
    (assoc : Associated a (a₁ * a₂)) {ψ : G →* R} (c : IsCont E.Λ ψ) (h0 : integ (y.f ∘ meas a₁) ψ = 0) :
    ∃ θ : MC.𝔸 B G, Associated θ a₂ ∧ ∀ A : G → E.Λ, (∀ x y, A (x * y) = A x + A y) →
      (∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ u ∈ U, A u ∈ maximalIdeal E.Λ ^ n) →
        integ (y.f ∘ meas a) (fun g => A g • ψ g) = integ (y.f ∘ meas θ) ψ * integ (y.f ∘ meas a₁) (fun g => A g • ψ g) := by
  obtain ⟨u, hu⟩ := assoc.symm
  refine ⟨a₂ * u, (associated_mul_unit_left a₂ u u.isUnit), fun A hA hAc => ?_⟩
  have e : a = a₁ * (a₂ * u) := by rw [← hu, mul_assoc]
  rw [e, leibniz (p := p) y c A hA hAc, h0, zero_mul, add_zero, mul_comm]

theorem c3_der_split' {a a₁ a₂ : MC.𝔸 B G} (assoc : Associated a (a₁ * a₂)) :
    ∃ θ : MC.𝔸 B G, Associated θ a₂ ∧ ∀ {p : ℕ} [IsFiniteZpModule p G] {R' : ArtinLocalAlgebra E.κ} (y : Tay E B R') [IsLocalHom y.pt] {ψ : G →* R'},
      IsCont E.Λ ψ → integ (y.f ∘ meas a₁) ψ = 0 → ∀ A : G → E.Λ, (∀ x y, A (x * y) = A x + A y) →
      (∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ u ∈ U, A u ∈ maximalIdeal E.Λ ^ n) →
        integ (y.f ∘ meas a) (fun g => A g • ψ g) = integ (y.f ∘ meas θ) ψ * integ (y.f ∘ meas a₁) (fun g => A g • ψ g) := by
  obtain ⟨u, hu⟩ := assoc.symm
  refine ⟨a₂ * u, (associated_mul_unit_left a₂ u u.isUnit), ?_⟩
  intro p _ R' y _ ψ c h0 A hA hAc
  have e : a = a₁ * (a₂ * u) := by rw [← hu, mul_assoc]
  rw [e, leibniz (p := p) y c A hA hAc, h0, zero_mul, add_zero, mul_comm]
end ArtinAllFieldsProofs.KuranishiAtP

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.S
open IntermediateField Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
def LG' : Prop := ForallGaloisModules fun p _ _ _ _ k u y π d m V₁ _ _ g₁ ev => ∀ (V : Type) [AddCommGroup V] [Module ℚ_[p] V] (ι : V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]) (g : GaloisGroupOverLine k u →* End ℚ_[p] V), IsNewPartAction d m ι g → finrank ℚ_[p] V ≤ p ^ m * (p - 1) →
  ev (∀ n (W : Submodule ℚ_[p] ((Fin n → V₁) × V)), (∀ w ∈ W, ∀ γ, (g₁ γ ∘ w.1, g γ w.2) ∈ W) → ∀ w ∈ W, (0, w.2) ∈ W) ∧
  ∀ (Ω' : Type) [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (Ψ : Submodule ℚ_[p] (V × V₁ →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω')), InertiaActsByCorrespondences₂ π d (fun γ => (g γ).prodMap (g₁ γ)) Ψ → (∃ ψ ∈ Ψ, ψ ∘ₗ .inl _ _ _ ≠ 0) →
    ev (∃ ψ ∈ Ψ, ψ ∘ₗ .inl _ _ _ ≠ 0 ∧ CommutesWithFiniteFixingPairs ι Set.univ (ψ ∘ₗ .inl _ _ _))
def OfS' : Prop := LG' → LC
end ProPGrothendieck.MotivicMarkedExtensions.S

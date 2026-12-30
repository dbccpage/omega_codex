import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Main

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas
open Module
open ProPGrothendieck.MotivicMarkedExtensions.T1 (ForallGaloisGroupExtensions)
def LayerIdempotentTraces (R : (_ _ _ : Prop) → Prop) (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop :=
  ∀ (O : OpenSubgroup P) (N : Subgroup E) (Δ : Subgroup N) [Δ.Normal] (H : Submodule ℂ_[p] (O → ℂ_[p])) (ϖ : N ⧸ Δ → κ → κ) (η : N ⧸ Δ →* End ℂ_[p] H),
  (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) → (∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1) → (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p ∅ → (∀ e : N, ϖ e = π e) →
  (∀ (e : N) (l : H) (x y : O), j y = e * j x * e.1⁻¹ → (η e l).1 y = l.1 x) → ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (r : ℕ) (C : Fin r → IntermediateField κ F) (ρ : _) (ε : _) (S : Set (N ⧸ Δ)),
    IsSmoothCurveAction C ϖ ρ ∧ ε ∈ Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p C) ∧ ε * ε = ε ∧ (∀ e, Commute ε (ρ e)) ∧ (∀ e ∈ S, LinearMap.trace _ _ (η e) = LinearMap.trace _ _ (ε * ρ e)) ∧ R (Dense S) (FrobeniusSetCondition ϖ S) (S = Set.univ)
def ForallIdempotentSurfaceExtensions (R : (_ _ _ : Prop) → Prop) : Prop := ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) →
  ((∃ p, p.Prime ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π) ↔ {p | ∃ _ : Fact (Nat.Prime p), LayerIdempotentTraces R p j π}.Infinite)
def IdempotentDenseTraces : Prop := ForallIdempotentSurfaceExtensions fun d _ _ => d
def IdempotentFrobeniusTraces : Prop := ForallIdempotentSurfaceExtensions fun _ f _ => f
end ProPGrothendieck.MonodromyTensorLemmas

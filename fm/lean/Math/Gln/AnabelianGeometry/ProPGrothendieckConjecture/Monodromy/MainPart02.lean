import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.MainPart03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas
open Module
def CompletedLayerIdempotentTraces (R : (_ _ _ : Prop) → Prop) (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (𝓘 : Set (Set P)) (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop :=
  ∀ (O : OpenSubgroup P) (N : Subgroup E) (Δ : Subgroup N) [Δ.Normal] (H : Submodule ℂ_[p] (O → ℂ_[p])) (ϖ : N ⧸ Δ → κ → κ) (η : N ⧸ Δ →* End ℂ_[p] H),
  (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) → (∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1) → (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ 𝓘} → (∀ e : N, ϖ e = π e) →
  (∀ (e : N) (l : H) (x y : O), j y = e * j x * e.1⁻¹ → (η e l).1 y = l.1 x) → ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (r : ℕ) (C : Fin r → IntermediateField κ F) (ρ : _) (ε : _) (S : Set (N ⧸ Δ)),
    IsSmoothCurveAction C ϖ ρ ∧ ε ∈ Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p C) ∧ ε * ε = ε ∧ (∀ e, Commute ε (ρ e)) ∧ (∀ e ∈ S, LinearMap.trace _ _ (η e) = LinearMap.trace _ _ (ε * ρ e)) ∧ R (Dense S) (FrobeniusSetCondition ϖ S) (S = Set.univ)
def ForallHyperbolicExtensions (R : (_ _ _ : Prop) → Prop) : Prop := MotivicMarkedExtensions.T1.K.ForallExtensionPreservingSubgroupUnion fun l _ _ _ P _ _ _ _ _ _ _ _ _ 𝓘 j π _ => ∀ g n (a b : Fin g → P) (x : Fin n → P), 3 ≤ 2 * g + n → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b x → 𝓘 = MarkedSurfaceGroups.MarkInertiaGroups x →
  (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π ↔ {p | ∃ _ : Fact (Nat.Prime p), CompletedLayerIdempotentTraces R p 𝓘 j π}.Infinite)
def HyperbolicDenseFrobeniusTraces : Prop := ForallHyperbolicExtensions (fun d _ _ => d) ∧ ForallHyperbolicExtensions fun _ f _ => f
end ProPGrothendieck.MonodromyTensorLemmas

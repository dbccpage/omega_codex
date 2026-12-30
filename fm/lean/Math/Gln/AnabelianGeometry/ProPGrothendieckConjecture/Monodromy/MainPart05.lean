import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.MainPart04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas
open Module
def MonodromyClauseRelation (R : (_ _ _ _ _ : Prop) → Prop) (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (𝓘 : Set (Set P)) (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop :=
  ∀ (U : OpenSubgroup E) (O : Subgroup P) (Γ : Subgroup (κ ≃ₐ[K] κ)) (H : Submodule ℂ_[p] (O → ℂ_[p])) (η : Γ → End ℂ_[p] H) (ϖ : Γ → κ → κ), O = U.toSubgroup.comap j → Γ = U.toSubgroup.map π → (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ 𝓘} → (∀ s, ϖ s = s.1) →
  (∀ e ∈ U, ∀ (s : Γ) (l : H) (x y : O), π e = s → j y = e * j x * e⁻¹ → (η s l).1 y = l.1 x) → ∃ (f : Γ → ℂ_[p]) (S : Set Γ), (∀ s ∈ S, LinearMap.trace _ _ (η s) = f s) ∧ R (IsVirtualCurveTrace ϖ f) (IsCorrespondenceTrace₂ ϖ f) (Dense S) (FrobeniusSetCondition ϖ S) (S = Set.univ)
def AllHyperbolicTypesCuspUnion (R : (_ _ _ _ _ : Prop) → Prop) : Prop := MotivicMarkedExtensions.T1.K.ForallExtensionPreservingSubgroupUnion fun l _ _ _ P _ _ _ _ _ _ _ _ _ 𝓘 j π _ => ∀ g n (a b : Fin g → P) (x : Fin n → P), 3 ≤ 2 * g + n → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b x → 𝓘 = MarkedSurfaceGroups.MarkInertiaGroups x →
  (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π ↔ {p | ∃ _ : Fact (Nat.Prime p), MonodromyClauseRelation R p 𝓘 j π}.Infinite)
def EulerProductWidestForm : Prop := AllHyperbolicTypesCuspUnion (fun v _ _ f _ => v ∧ f) ∧ AllHyperbolicTypesCuspUnion fun v c d f _ => (v ∨ c) ∧ (d ∨ f)
end ProPGrothendieck.MonodromyTensorLemmas

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Main

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas
open Module
open ProPGrothendieck.MotivicMarkedExtensions.T1 (ForallGaloisGroupExtensions)
section
variable {p : ℕ} [Fact p.Prime] {κ Γ : Type} [Field κ] [Group Γ] [TopologicalSpace Γ] (ϖ : Γ → κ → κ) (f : Γ → ℂ_[p])
def IsCurveCohomologyTrace : Prop := ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (r : ℕ) (C : Fin r → IntermediateField κ F) (ρ : _), IsSmoothCurveAction C ϖ ρ ∧ ∀ e, f e = LinearMap.trace _ _ (ρ e)
def IsVirtualCurveTrace : Prop := ∃ d ≠ (0 : ℕ), ∃ f', IsCurveCohomologyTrace ϖ f' ∧ IsCurveCohomologyTrace ϖ (d • f + f')
def IsCorrespondenceTrace₂ : Prop := ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (r : ℕ) (C : Fin r → IntermediateField κ F) (ρ : _) (B : _), IsSmoothCurveAction C ϖ ρ ∧ B ∈ Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p C) ∧
  ∀ e, Commute B (ρ e) ∧ f e = LinearMap.trace _ _ (B * ρ e)
end
def LayerTraceConditions (R : (_ _ _ _ _ : Prop) → Prop) (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop :=
  ∀ (U : OpenSubgroup E) (O : Subgroup P) (Γ : Subgroup (κ ≃ₐ[K] κ)) (H : Submodule ℂ_[p] (O → ℂ_[p])) (η : Γ → End ℂ_[p] H) (ϖ : Γ → κ → κ), O = U.toSubgroup.comap j → Γ = U.toSubgroup.map π → (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p ∅ → (∀ s, ϖ s = s.1) →
  (∀ e ∈ U, ∀ (s : Γ) (l : H) (x y : O), π e = s → j y = e * j x * e⁻¹ → (η s l).1 y = l.1 x) → ∃ (f : Γ → ℂ_[p]) (S : Set Γ), (∀ s ∈ S, LinearMap.trace _ _ (η s) = f s) ∧ R (IsVirtualCurveTrace ϖ f) (IsCorrespondenceTrace₂ ϖ f) (Dense S) (FrobeniusSetCondition ϖ S) (S = Set.univ)
def ForallGeneralSurfaceExtensions (R : (_ _ _ _ _ : Prop) → Prop) : Prop := ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) →
  ((∃ p, p.Prime ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π) ↔ {p | ∃ _ : Fact (Nat.Prime p), LayerTraceConditions R p j π}.Infinite)
def LayerEulerProductIdentity : Prop := ForallGeneralSurfaceExtensions fun v _ _ f _ => v ∧ f
def GeneralTraceTheorem : Prop := ForallGeneralSurfaceExtensions fun v c d f _ => (v ∨ c) ∧ (d ∨ f)
end ProPGrothendieck.MonodromyTensorLemmas

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas
open Module NumberField
open ProPGrothendieck.MotivicMarkedExtensions.T1 (ForallGaloisGroupExtensions)
section
variable {p : ℕ} [Fact p.Prime] {κ F Γ : Type} [Field κ] [Field F] [Algebra κ F] [Group Γ] [TopologicalSpace Γ] {r : ℕ}
def IsSmoothCurveAction (C : Fin r → IntermediateField κ F) (ϖ : Γ → κ → κ) (ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)) : Prop := ∃ (σ : Γ →* Equiv.Perm (Fin r)) (a : Γ → Fin r → RingAut F),
  (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧ ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (ϖ e) (σ e) (a e) (ρ e)
def FrobeniusSetCondition {Γ : Type} (ϖ : Γ → κ → κ) (S : Set Γ) : Prop := ∃ n ≠ (0 : ℕ), ∀ (w : Ideal (𝓞 κ)) (q : ℕ) e, w.IsMaximal → (n : 𝓞 κ) ∉ w → 1 < q → (∀ x y : 𝓞 κ, y = ϖ e x → y - x ^ q ∈ w) → e ∈ S
end
def LayerTracesOfCompleteCurves (R : (_ _ _ : Prop) → Prop) (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop :=
  ∀ (O : OpenSubgroup P) (N : Subgroup E) (Δ : Subgroup N) [Δ.Normal] (H : Submodule ℂ_[p] (O → ℂ_[p])) (ϖ : N ⧸ Δ → κ → κ) (η : N ⧸ Δ →* End ℂ_[p] H),
  (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) → (∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1) → (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p ∅ → (∀ e : N, ϖ e = π e) →
  (∀ (e : N) (l : H) (x y : O), j y = e * j x * e.1⁻¹ → (η e l).1 y = l.1 x) → ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (r : ℕ) (C : Fin r → IntermediateField κ F) (ρ : _) (S : Set (N ⧸ Δ)),
    IsSmoothCurveAction C ϖ ρ ∧ (∀ e ∈ S, LinearMap.trace _ _ (η e) = LinearMap.trace _ _ (ρ e)) ∧ R (Dense S) (FrobeniusSetCondition ϖ S) (S = Set.univ)
def ForallClosedSurfaceExtensions (R : (_ _ _ : Prop) → Prop) : Prop := ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) →
  ((∃ p, p.Prime ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π) ↔ {p | ∃ _ : Fact (Nat.Prime p), LayerTracesOfCompleteCurves R p j π}.Infinite)
def ClosedSurfaceDenseTraces : Prop := ForallClosedSurfaceExtensions fun d _ _ => d
def ClosedSurfaceFrobeniusTraces : Prop := ForallClosedSurfaceExtensions fun _ f _ => f
def ExistsClosedSurfaceExtension : Prop := ∀ r ≥ 2, ¬ ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ a b : Fin r → P, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) → {p | ∃ _ : Fact (Nat.Prime p), LayerTracesOfCompleteCurves (fun _ _ a => a) p j π}.Finite
end ProPGrothendieck.MonodromyTensorLemmas

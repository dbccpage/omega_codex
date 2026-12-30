import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
def LayerCohomologyFromCurves (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop :=
  ∀ O : OpenSubgroup P, ∃ (Δ F : Type) (_ : Group Δ) (_ : TopologicalSpace Δ) (_ : MeasureValuedCocycles.Pf Δ) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (f : Δ →* E) (r : ℕ) (C : Fin r → IntermediateField κ F) (σ : Δ →* Equiv.Perm (Fin r))
    (a : Δ → Fin r → RingAut F) (ρ : Δ → Module.End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)) (S : AbsoluteGenusZero.CurveHomProduct p C →ₗ[ℂ_[p]] O → ℂ_[p]), Continuous f ∧ IsOpen (f.range : Set E) ∧ Set.range S = AbsoluteGenusZero.PadicComplexHoms p ∅ ∧
      (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧
      ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π (f e)) (σ e) (a e) (ρ e) ∧ ∀ x : O, ∃ y : O, j y = f e * j x * (f e)⁻¹ ∧ ∀ v, S (ρ e v) y = S v x
def SurfaceGroupNumberFieldStatement : Prop := ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) →
  ((∃ p, p.Prime ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π) ↔ {p | ∃ _ : Fact (Nat.Prime p), LayerCohomologyFromCurves p j π ∧ IsMotivicExtension p j π}.Infinite)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K

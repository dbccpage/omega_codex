import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Statement

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E.B
open Filter Topology Module ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ))
def LayerTraceIsCurveCoefficient : Prop :=
  ∀ O : OpenSubgroup P, ∃ (Δ F : Type) (_ : Group Δ) (_ : TopologicalSpace Δ) (_ : Pf Δ) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (f : Δ →* E) (r : ℕ) (C : Fin r → IntermediateField κ F) (σ : Δ →* Equiv.Perm (Fin r))
    (a : Δ → Fin r → RingAut F) (ρ : Δ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)) (B : End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)), Continuous f ∧ IsOpen (f.range : Set E) ∧ (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧
      ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π (f e)) (σ e) (a e) (ρ e) ∧ (∀ x : O, ∃ y : O, j y = f e * j x * (f e)⁻¹) ∧ ∀ H η, IsLayerAction j (O := O) (f e) (H := H) η → η.trace _ _ = (B * ρ e).trace _ _
def RootInclusion : Prop := HasRelatedCurveAction p j π fun O e _ _ _ ρ => ∀ α, IsLayerEigenvalue j O e α → ρ.HasEigenvalue α
end
def ForAllLayerActionSettingsVariant (R : (_ _ _ _ _ : Prop) → Prop) : Prop := AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => (∃ g, IsSurfaceGroupOfGenus P g) ∨ IsProPSurfaceGroup₃ p P → R (LayerCohomologyFromCurves p j π) (LayerTraceIsCurveCoefficient p j π) (RootInclusion p j π) (AuxiliaryRootCondition p j π) (IsInertiaUnipotent p j π)
def LayerActionAuxiliaryStatement : Prop := ForAllLayerActionSettingsVariant fun a s _ _ _ => a → s
def LayerRootLemma1 : Prop := ForAllLayerActionSettingsVariant fun _ s e _ _ => s → e
def LayerRootLemma2 : Prop := ForAllLayerActionSettingsVariant fun _ _ e z u => e → z ∧ u
def T3 : Prop := AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => IsProPSurfaceGroup₃ p P → LayerTraceIsCurveCoefficient p j π → HasWeightsZeroOne₃ p j π
def LayerRootLemma3 : Prop := AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => ∀ g, IsSurfaceGroupOfGenus P g → LayerTraceIsCurveCoefficient p j π → HasWeightsZeroOne₃ p j π
def SecondHomologyCyclotomicVariant : Prop := AA fun p _ K κ P _ _ _ _ _ _ _ _ _ _ j π => AuxiliaryRootCondition p j π → HasWeightsZeroOne₃ p j π → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) → ∃ μ, ActsOnSecondHomologyBy₃ μ j π a b ∧ ∀ᶠ s in 𝓝 1, μ s = cy p K κ s
def LA : Prop := AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => ∀ g, IsSurfaceGroupOfGenus P g → LayerTraceIsCurveCoefficient p j π → IsMotivicExtension p j π → ∀ ι, ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (M : IntermediateField (Qb p) Ω) (h : Ge M →* P), IsFunctionFieldOfGenus (Qb p) M g ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h ∧ Lo ι h j π
def MonodromyFinalStatementVariant : Prop := ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) →
  ((∃ p, p.Prime ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π) ↔ {p | ∃ _ : Fact (Nat.Prime p), LayerTraceIsCurveCoefficient p j π ∧ IsMotivicExtension p j π}.Infinite)
def LayerRootLemma4 : Prop := (P2 → CurveUnramifiedAlmostEverywhere → LayerRootLemma2) ∧ (T3 → LayerRootLemma3) ∧ (X.EtaNormClaim → SecondHomologyCyclotomicVariant) ∧ (LayerActionLemma4 → LayerRootLemma1 → LayerRootLemma2 → SecondHomologyCyclotomicVariant → T3 → LayerRootLemma3 → LocalExtensionStatement → LA) ∧ (C1 → LA → LayerActionAuxiliaryStatement → LayerRootLemma1 → LayerRootLemma2 → E.NoMonodromyStatement → K.InertiaActionStatement → G0 → K.NecessityAuxiliaryStatement → MonodromyFinalStatementVariant)
end ProPGrothendieck.MonodromyTensorLemmas.E.B

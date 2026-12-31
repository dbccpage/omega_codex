import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
def IsDerivationAlong₅ (ψ : Pt p V) (l : V → ℂ_[p]) (D : ℂ_[p] →+ ℂ_[p]) : Prop := (∀ a b, D (a * b) = a * D b + D a * b) ∧ ∀ (a : ℕ → V →₀ ℤ) u v, Filter.Tendsto (fun n => (a n).sum fun y c => c * ψ y) Filter.atTop (nhds u) →
  Filter.Tendsto (fun n => (a n).sum fun y c => c * (ψ y * l y)) Filter.atTop (nhds v) → D u = v
def ts (S' S : Submodule ℂ_[p] (V → ℂ_[p])) (k : V → V) : ℂ_[p] := LinearMap.trace _ _ (Classical.epsilon fun A : Module.End ℂ_[p] (S.map S'.mkQ) => ∀ c (m : c ∈ S), (A ⟨_, c, m, rfl⟩).1 = S'.mkQ (c ∘ k))
end
def GenericPointDerivations₂ : Prop := ForAllTopologicalGroupsAtPrime fun p _ V _ _ => ∀ (S : Set (Pt p V)) ψ, ∀ l ∈ ContinuousTwistedCocycles (1 : Pt p V), ∀ m ∈ ContinuousTwistedCocycles (1 : Pt p V), IsGenericPointOf S ψ → (S = Set.univ → ∃ D, IsDerivationAlong₅ ψ l D) ∧ (IsPrimeDivisorOfDisc S → ∃ a b : ℂ_[p], (a ≠ 0 ∨ b ≠ 0) ∧ ∃ D, IsDerivationAlong₅ ψ (a • l + b • m) D)
def StepsDeterminedByTraces : Prop := ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ U => ∀ K ≤ HomologyTrivialStabilizer p G U, ∀ (ψ : Pt p U) S' S, Continuous ψ → ψ ≠ 1 → IsSimpleStep₃ (rs K U) ψ S' S → (∀ (χ : Pt p U) T' T, Continuous χ → IsSimpleStep₃ (rs K U) χ T' T →
  (an (rs K U) S' S = an (rs K U) T' T ↔ ∀ k ∈ rs K U, ts S' S k = ts T' T k)) ∧ ∀ l ∈ ContinuousTwistedCocycles (1 : Pt p U), ∀ D, IsDerivationAlong₅ ψ l D → (Kw (rs K U) ψ S' S l ↔ ∀ k ∈ rs K U, D (ts S' S k) = 0)
def ClassCutOutByBoundedElement : Prop := ForAllGroupsAndSublayers fun p _ _ _ _ _ G U₀ U => ∀ K ≤ HomologyTrivialStabilizer p G U, ∀ W, U ≤ W → W ≤ U₀ → ∀ t : Prop, ∃ b : Pt p U → (U → U) →₀ ℂ_[p], (∀ k, (b · k) ∈ BoundedCharacterFunctions p U) ∧ (∃ T : Finset (U → U), ↑T ⊆ rs K U ∧ ∀ ψ, (b ψ).support ⊆ T) ∧
  HoldsOffThinSet fun ψ => ∀ S' S, IsSimpleStep₃ (rs K U) ψ S' S → ((R2' W (rs K U) ψ S' S ↔ t) → b ψ ∈ an (rs K U) S' S) ∧ (¬ (R2' W (rs K U) ψ S' S ↔ t) → ∀ c ∈ S, ((b ψ).sum fun k a => a • c ∘ k) ∈ S' → c ∈ S')
def OfW : Prop := GenericPointDerivations₂ → StepsDeterminedByTraces → ClassCutOutByBoundedElement
end ProPGrothendieck.VirtuallySolubleAction

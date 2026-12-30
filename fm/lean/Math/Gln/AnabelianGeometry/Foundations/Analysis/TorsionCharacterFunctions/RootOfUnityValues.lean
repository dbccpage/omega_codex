import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.FunctionalEquation

noncomputable section

namespace PadicSections.G.Kal

open Matrix
def FirstStepStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀),
  (∀ γ δ t, D.v (γ * δ) t = D.v γ t * D.v δ (tw (D.ρ γ) t)) ∧ (∀ t, D.v 1 t = 1) ∧ ∀ γ, D.ρ γ = 1 → D.v γ 1 = 1
def RootOfUnityValueAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀),
  D.X → ∀ γ ∈ D.FoxRepresentationKernel, ∀ t, t ≠ 1 → ∃ N : ℕ, 1 ≤ N ∧ (D.a γ t).det ^ N = D.v γ t ^ N
def RootOfUnityValuedIntegralFunction : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T]
    (f : Tor l T → Kb l), Bd ⊥ 1 f → f 1 = 1 → (∀ t, ∃ N : ℕ, 1 ≤ N ∧ f t ^ N = 1) → ∃ y, ∀ t, f t = t.1 y
def SpecializationPlaceReduction : Prop := AdditiveGroupProposition → ConditionAtPrimeL → FirstStepStatement
def RootOfUnityValueReduction : Prop := FirstStepStatement → RootOfUnityValueAuxiliary → RootOfUnityValuedIntegralFunction → RootOfUnityValueProperty

end PadicSections.G.Kal

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.InfiniteOuterImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
def InfiniteImageOnCompletedLevel : Prop := AW' fun p _ K Ω _ _ _ L C => HasInfiniteOuterImage₂ {p} L C → ∃ M : IntermediateField K Ω, L ≤ M ∧ M.FG ∧ (∀ s ∈ NuS L C {p}, ∀ x ∈ M, s.1 x = x) ∧ (∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M ∅ {p}) ∧ HasInfiniteOuterImage₂ {p} M ∅
def PowerSurvivesOnCompletedLevel : Prop := AW' fun p _ K Ω _ _ _ L C => ∀ x : ProPGrothendieck.Ge L, (∀ V, IsPlaceTrivialOnConstants K V → ∀ t : ProPGrothendieck.Ge L, (∀ y ∈ V, V.valuation (t.1 y - y) < 1) → t * x⁻¹ ∉ NuS L C {p}) → ∀ M : IntermediateField K Ω, L ≤ M → M.FG →
  (∀ s ∈ NuS L C {p}, ∀ y ∈ M, s.1 y = y) → ∃ (M' : IntermediateField K Ω) (k : ℕ) (u : ProPGrothendieck.Ge M'), M ≤ M' ∧ M'.FG ∧ (∀ s ∈ NuS L C {p}, ∀ y ∈ M', s.1 y = y) ∧ (∀ y, u.1 y = (x ^ k).1 y) ∧ u ∉ NuS M' ∅ {p}
def ClosedAbelianProcyclic : Prop := AB' fun _ _ _ _ Q _ _ _ _ _ _ _ _ => (∃ a b : Q, a * b ≠ b * a) → ∀ D : Subgroup Q, IsClosed (D : Set Q) → (∀ a ∈ D, ∀ b ∈ D, a * b = b * a) → ∃ x : Q, closure (Subgroup.zpowers x : Set Q) = D
def InfiniteImageImplications : Prop := SubPadicGaloisFieldClass → TrivialCentraliserInfiniteImageUp → (FiniteImageActsLinearly → InfiniteImageOnCompletedLevel) ∧ (TrivialActionPreservesCusps → PowerSurvivesOnCompletedLevel) ∧ (InfiniteImageOnCompletedLevel → PowerSurvivesOnCompletedLevel → ClosedAbelianProcyclic → StableClassOverGaloisExtension → InertiaElementCriterion) ∧ (ClosedAbelianProcyclic → InertiaElementCriterion → NN → InfiniteImageNonInertialCase)
end ProPGrothendieck.HyperbolicCurves

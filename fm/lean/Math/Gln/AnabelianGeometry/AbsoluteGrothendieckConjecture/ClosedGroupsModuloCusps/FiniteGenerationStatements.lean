import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem Matrix
open AbsoluteGrothendieck.T0 (PS Gen WeightedEulerOperator HolomorphicFunctions HLe)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Fg_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (m h k k' : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (r : Fin (m + 1) → ℝ) (x : CC) (A : Matrix (Fin k) (Fin k) (PS m CC)) (L : Matrix (Fin k') (Fin k) (PS m CC))
    (E : Set (Fin k → PS m CC)), m ≤ 1 → LeafAlmostInvariantDescent.Lin io β → Gen β r →
    E = {w | (∀ i, w i ∈ HolomorphicFunctions β r) ∧ L *ᵥ w = 0 ∧
      ∀ i, WeightedEulerOperator (Fin.cons 1 0) (w i) + (A *ᵥ w) i = MvPowerSeries.C x * MvPowerSeries.X 0 * w i} →
    ∃ (q : ℕ) (e : Fin q → Fin k → PS m CC) (C : ℝ), 0 ≤ C ∧ (∀ j, e j ∈ E) ∧ ∀ w ∈ E, ∀ K : ℝ, 0 ≤ K →
      (∀ i, HLe β r (w i) K) → ∃ a : Fin q → PS m CC, (∀ j, HLe β r (a j) (C * K)) ∧ w = ∑ j, a j • e j
def EigenvectorExpansionOfFiniteGeneration : Prop := Fg_Cut p → HolomorphicEigenvectorExpansion p

end
end AbsoluteGrothendieck.ClosedSurfaceClasses

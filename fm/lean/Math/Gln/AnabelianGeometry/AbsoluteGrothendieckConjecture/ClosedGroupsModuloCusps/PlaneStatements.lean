import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.PlaneLattice

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open AbsoluteGrothendieck.L0 (Eqv)
open AbsoluteGrothendieck.T0 (PS Gen WeightedEulerOperator)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions IsMultiplicativeSpectralNorm GenericAtAllScales pr)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Classical in
def Bd_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h k : ℕ) (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (r : Fin 2 → ℝ)
    (XX : Finset CC) (la : ℝ), (∀ a, ‖io a‖ = ‖a‖) → DiscClassDeformation.Lin io β → β 0 ≠ 0 → GenericAtAllScales β r →
    (∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖β 0 a‖) → (∀ y ∈ XX, ∀ y' ∈ XX, Eqv (β 0) y y' → y = y') →
    (∀ n : ℕ, ∃ ν, IsMultiplicativeSpectralNorm β (pr p n r) ν) ∧
    ∃ (C : ℝ) (n0 : ℕ), ∀ n : ℕ, n0 ≤ n → ∀ ν : PS 1 CC → ℝ, IsMultiplicativeSpectralNorm β (pr p n r) ν →
      ∀ (A : Matrix (Fin k) (Fin k) (PS 1 CC)) (q : ℕ) (ε : Fin q → Fin k → PS 1 CC) (x : Fin q → CC)
        (a : Fin q → PS 1 CC) (x0 : CC) (K : ℝ),
        (∀ i j, A i j ∈ CharacterSumFunctions β Set.univ (pr p n r) ∧ ν (A i j) ≤ la * (p : ℝ) ^ n) →
        (∀ j, x j ∈ XX ∧ a j ∈ CharacterSumFunctions β Set.univ (pr p n r) ∧ (∀ i, ε j i ∈ CharacterSumFunctions β Set.univ (pr p n r)) ∧
          ∀ i, WeightedEulerOperator ![1, 0] (ε j i) + (A *ᵥ ε j) i = MvPowerSeries.C (x j) * MvPowerSeries.X 0 * ε j i) →
        (∀ i, ν ((∑ j, a j • ε j) i) ≤ K) →
        ∀ i, ν ((∑ j ∈ Finset.univ.filter (fun j => x j = x0), a j • ε j) i) ≤ C * K
def Bd_Of : Prop := C3_Cut → Bd_Cut p

def PlaneSplittingImplication : Prop := Dat_Cut p → Gen_Cut p → L1_Cut p → S_Cut p → RowsToColumnsTransfer p → HolomorphicEigenvectorExpansion p → GaussLineGradedMatrixExists p → Bd_Cut p →
  Up.ConstantClassPlane.PlaneSplittingModCuspVector p

end
end AbsoluteGrothendieck.ClosedSurfaceClasses

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.PiecewisePolynomials

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}

variable (ρ) {g : ℕ} (β : Fin g × Bool → V)
  (L : Fin g × Bool → Fin g × Bool → Fin g × Bool → Fin g × Bool → (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
def FunctionalFamilyHasOrder (a b : ℕ) : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ ψ ∈ piecewisePolynomials ρ V k (TotalAndWeightOneDegreeBelow n b), ∀ B : ℝ, 0 ≤ B →
  (∀ w : V, ‖ψ w‖ ≤ B) → ∀ r s i j : Fin g × Bool, ‖L r s i j ψ‖ ≤ C * (p : ℝ) ^ (a * k) * B
def FunctionalFamilyVanishesToOrder (n b : ℕ) : Prop := ∀ k : ℕ, ∀ ψ ∈ piecewisePolynomials ρ V k (TotalAndWeightOneDegreeBelow n b), ∀ r s i j : Fin g × Bool, L r s i j ψ = 0
variable (V) in
def allPiecewisePolynomials (b : ℕ) : Set (V → ℂ_[p]) := {ψ | ∃ k n : ℕ, ψ ∈ piecewisePolynomials ρ V k (TotalAndWeightOneDegreeBelow n b)}

variable (p) in
def CommutatorFunctionalAnalyticBounds : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, IsOpenNormalOverN V → ∀ (g : ℕ) (α β : Fin g → V), Gen p ρ V g α β → 2 ≤ g →
    ∀ (γ : Fin g × Bool → V), (∀ r : Fin g × Bool, (γ r : F) = gn α β r) → ∀ (a b : ℕ)
      (L : Fin g × Bool → Fin g × Bool → Fin g × Bool → Fin g × Bool → (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]),
      FunctionalFamilyHasOrder ρ L a b →
      (FunctionalFamilyVanishesToOrder ρ L (a + 1) b → ∀ n : ℕ, ∀ φ ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow n b), ∀ r s i j : Fin g × Bool, L r s i j φ = 0) ∧
      (FunctionalFamilyVanishesToOrder ρ L a b → CommutatorFunctionalRelations γ (allPiecewisePolynomials ρ V b) L → ∃ κ : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
        (∀ d : ℕ × ℕ, d.1 + d.2 ≠ a → ∀ m ∈ Mon p ρ V d, κ m = 0) ∧
        ∀ φ ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 3) b), ∀ r s i j : Fin g × Bool, L r s i j φ = κ (commutatorValueOperator γ r s i j φ))

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators

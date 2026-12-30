import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statement

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def Pin (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (Q : Dist p F) : Prop :=
  ∀ N : Subgroup F, IsOpen (N : Set F) → ∀ d ∈ Subgroup.normalizer (N : Set F),
    ∀ (j : ℕ) (W : Finset ℤ_[p]) (D c : Module.End ℚ_[p] (ContinuousPadicHoms p N)),
      Kills p φ E N j W → IsWeightEndomorphism p φ E N j D → IsConjugationEndomorphism p N d c →
      ∀ f, IsInd p f {x | d⁻¹ * x ∈ N} →
        Q f = algebraMap ℚ_[p] ℂ_[p]
          (LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c) / (N.index : ℚ_[p]))

def CoreAb (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) : Prop :=
  Core p φ E ∧ ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V

end Group

def PadicHomsFiniteDimensional : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (N : Subgroup F), IsOpen (N : Set F) → HasAbelianisationCoordinates p N →
    FiniteDimensional ℚ_[p] (ContinuousPadicHoms p N)

def T1_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]),
    CoreAb p φ E → ∃ Q : Dist p F, Rat p Q ∧ Pin p φ E m Q

def T2_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (Q : Dist p F),
    CoreAb p φ E → Pin p φ E m Q → ∀ V : Subgroup F, IsOpen (V : Set F) → HasIntegralCharacterTransforms p Q V

def T3_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (Q : Dist p F),
    CoreAb p φ E → Pin p φ E m Q → HypPow p Q

def T4_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (Q : Dist p F),
    CoreAb p φ E → Pin p φ E m Q → Inv p Q φ ∧ ∀ g : F, Inv p Q fun x => g * x * g⁻¹

def FreeSubgroupKillingPolynomial : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]),
    CoreAb p φ E → ∀ V : Subgroup F, IsOpen (V : Set F) → IsFreeProP p V → HasPrincipalUnitEigenvalues p φ V

def SurfaceSubgroupKillingPolynomial : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]),
    CoreAb p φ E → ∀ V : Subgroup F, IsOpen (V : Set F) → SurfH2 p φ E m V → HasPrincipalUnitEigenvalues p φ V

def FreeSubgroupTraceBound : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (Q : Dist p F),
    CoreAb p φ E → Pin p φ E m Q → ∀ V : Subgroup F, IsOpen (V : Set F) → IsFreeProP p V →
      HasOrderTwoGrowthOnCosets p Q V

def SurfaceSubgroupTraceBound : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (Q : Dist p F),
    CoreAb p φ E → Pin p φ E m Q → ∀ V : Subgroup F, IsOpen (V : Set F) → SurfH2 p φ E m V →
      HasOrderTwoGrowthOnCosets p Q V

def TracePowCoprimeEqTrace : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    (X : Module.End ℚ_[p] M) (n b : ℕ), X ^ p ^ n = 1 → b.Coprime p →
    LinearMap.trace ℚ_[p] M (X ^ b) = LinearMap.trace ℚ_[p] M X

def E1_Cut : Prop :=
  ∀ E : ℤ_[p] → ℤ_[p], IsExp p E →
    Function.Injective E ∧ (∀ (n : ℕ) (t : ℤ_[p]), E (n * t) = E t ^ n) ∧
    (∀ t, ‖E t - 1‖ = ‖t‖ * ‖E 1 - 1‖) ∧
    ∀ w s, ‖(E (w * s) - 1) - w * (E s - 1)‖ ≤ ‖E s - 1‖ ^ 2

end
end AbsoluteGrothendieck.SecondMomentModules

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def D1_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]),
    CoreAb p φ E → ∀ N : Subgroup F, IsOpen (N : Set F) → ∀ (j : ℕ) (W : Finset ℤ_[p]),
      Kills p φ E N j W →
      ∃ D : Module.End ℚ_[p] (ContinuousPadicHoms p N), IsWeightEndomorphism p φ E N j D ∧ ∀ D', IsWeightEndomorphism p φ E N j D' → D' = D

def WeightEndomorphismLevelIndependent : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]),
    CoreAb p φ E → ∀ N : Subgroup F, IsOpen (N : Set F) →
      ∀ (j j' : ℕ) (W W' : Finset ℤ_[p]) (D : Module.End ℚ_[p] (ContinuousPadicHoms p N)),
      Kills p φ E N j W → Kills p φ E N j' W' → IsWeightEndomorphism p φ E N j D → IsWeightEndomorphism p φ E N j' D

def C1_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (N : Subgroup F), IsOpen (N : Set F) →
    ∀ d ∈ Subgroup.normalizer (N : Set F),
      ∃ c : Module.End ℚ_[p] (ContinuousPadicHoms p N), IsConjugationEndomorphism p N d c ∧ ∀ c', IsConjugationEndomorphism p N d c' → c' = c

end
end AbsoluteGrothendieck.SecondMomentModules

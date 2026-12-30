import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.Endomorphisms

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def killsLevelSucc : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]),
    IsExp p E → ∀ (V : Subgroup F) (j : ℕ) (W : Finset ℤ_[p]), Kills p φ E V j W →
      Kills p φ E V (j + 1) W

def existsAdmissibleLevel : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]),
    CoreAb p φ E → ∀ N : Subgroup F, IsOpen (N : Set F) →
      ∃ (j : ℕ) (W : Finset ℤ_[p]) (D : Module.End ℚ_[p] (ContinuousPadicHoms p N)),
        Kills p φ E N j W ∧ Triv (φ ^ p ^ j : MulAut F) N ∧ IsWeightEndomorphism p φ E N j D ∧
          ∀ D', IsWeightEndomorphism p φ E N j D' → D' = D

def weightEndomorphismDiagonalizable : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p])
    (N : Subgroup F) (j : ℕ) (D : Module.End ℚ_[p] (ContinuousPadicHoms p N)),
    IsWeightEndomorphism p φ E N j D → (∀ D', IsWeightEndomorphism p φ E N j D' → D' = D) →
      (⨆ w : ℤ_[p], Module.End.eigenspace D (w : ℚ_[p])) = ⊤

def conjugationCommutesWeight : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p])
    (N : Subgroup F) (j : ℕ) (D : Module.End ℚ_[p] (ContinuousPadicHoms p N)),
    Triv (φ ^ p ^ j : MulAut F) N → IsWeightEndomorphism p φ E N j D → (∀ D', IsWeightEndomorphism p φ E N j D' → D' = D) →
      ∀ d ∈ Subgroup.normalizer (N : Set F), ∀ c, IsConjugationEndomorphism p N d c → Commute D c

def conjugationEndomorphismPowers : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] (N : Subgroup F),
    (∀ d ∈ Subgroup.normalizer (N : Set F), ∀ c, IsConjugationEndomorphism p N d c → ∀ b : ℕ, IsConjugationEndomorphism p N (d ^ b) (c ^ b)) ∧
      ∀ d ∈ N, ∀ c, IsConjugationEndomorphism p N d c → c = 1

def traceDiagonalizableCommutingPow : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    (D X : Module.End ℚ_[p] M) (m : ℚ_[p]) (n b : ℕ),
    (⨆ w : ℤ_[p], Module.End.eigenspace D (w : ℚ_[p])) = ⊤ → Commute D X →
      X ^ p ^ n = 1 → b.Coprime p →
        LinearMap.trace ℚ_[p] M (D * (D - m • 1) * X ^ b) =
          LinearMap.trace ℚ_[p] M (D * (D - m • 1) * X)

end
end AbsoluteGrothendieck.SecondMomentModules

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.Endomorphisms

namespace AbsoluteGrothendieck.SecondMomentModules.T1
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def locallyConstantFactorsThroughCosets : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (f : LocallyConstant F ℂ_[p]),
    ∃ N : Subgroup F, IsOpen (N : Set F) ∧ N.Normal ∧ ∀ x y, x⁻¹ * y ∈ N → f x = f y

def killsLevelMonotone : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]),
    IsExp p E → ∀ (V : Subgroup F) (j k : ℕ) (W : Finset ℤ_[p]),
      Kills p φ E V j W → Kills p φ E V (j + k) W

def restrictInjectiveOntoInvariants : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (N N' : Subgroup F) (h : N' ≤ N),
    IsOpen (N : Set F) → IsOpen (N' : Set F) → N'.Normal →
    (∀ lam : ContinuousPadicHoms p N, (∀ x : N', (lam : N → ℚ_[p]) (Subgroup.inclusion h x) = 0) → lam = 0) ∧
    ∀ lam' : ContinuousPadicHoms p N',
      (∀ n ∈ N, ∀ x y : N', (y : F) = n * x * n⁻¹ →
        (lam' : N' → ℚ_[p]) y = (lam' : N' → ℚ_[p]) x) →
      ∃ lam : ContinuousPadicHoms p N, ∀ x : N', (lam : N → ℚ_[p]) (Subgroup.inclusion h x) = (lam' : N' → ℚ_[p]) x

def weightCommutesConjAndRestrict : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]), CoreAb p φ E →
    ∀ (N N' : Subgroup F) (h : N' ≤ N), IsOpen (N : Set F) → IsOpen (N' : Set F) → N'.Normal →
    ∀ (j : ℕ) (W W' : Finset ℤ_[p]) (D : Module.End ℚ_[p] (ContinuousPadicHoms p N))
      (D' : Module.End ℚ_[p] (ContinuousPadicHoms p N')),
      Kills p φ E N j W → Kills p φ E N' j W' → Triv (φ ^ p ^ j : MulAut F) N' →
      IsWeightEndomorphism p φ E N j D → IsWeightEndomorphism p φ E N' j D' →
      (∀ (n : F) (c : Module.End ℚ_[p] (ContinuousPadicHoms p N')), IsConjugationEndomorphism p N' n c → D' * c = c * D') ∧
      ∀ (lam : ContinuousPadicHoms p N) (lam' : ContinuousPadicHoms p N'),
        (∀ x : N', (lam' : N' → ℚ_[p]) x = (lam : N → ℚ_[p]) (Subgroup.inclusion h x)) →
        ∀ x : N', ((D' lam' : ContinuousPadicHoms p N') : N' → ℚ_[p]) x =
          ((D lam : ContinuousPadicHoms p N) : N → ℚ_[p]) (Subgroup.inclusion h x)

def traceCosetSumFormula : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]), CoreAb p φ E →
    ∀ (N N' : Subgroup F), IsOpen (N : Set F) → IsOpen (N' : Set F) → N'.Normal → N' ≤ N →
    ∀ d ∈ Subgroup.normalizer (N : Set F),
    ∀ (j j' : ℕ) (W W' : Finset ℤ_[p]) (D c : Module.End ℚ_[p] (ContinuousPadicHoms p N))
      (D' : Module.End ℚ_[p] (ContinuousPadicHoms p N')) (c' : F → Module.End ℚ_[p] (ContinuousPadicHoms p N')),
      Kills p φ E N j W → IsWeightEndomorphism p φ E N j D → IsConjugationEndomorphism p N d c →
      Kills p φ E N' j' W' → IsWeightEndomorphism p φ E N' j' D' → (∀ x, IsConjugationEndomorphism p N' x (c' x)) →
      ∑ᶠ q ∈ {q : F ⧸ N' | d⁻¹ * Quotient.out q ∈ N},
          LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N') (D' * (D' - (m : ℚ_[p]) • 1) * c' (Quotient.out q)) =
        (N'.relIndex N : ℚ_[p]) * LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c)

end
end AbsoluteGrothendieck.SecondMomentModules.T1

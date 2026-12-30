import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.Endomorphisms

namespace AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def invarianceOfCosetIndicators : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (Q : Dist p F) (T : MulAut F),
    (∀ N0 : Subgroup F, IsOpen (N0 : Set F) → N0.Normal → ∃ N : Subgroup F,
      IsOpen (N : Set F) ∧ N ≤ N0 ∧ Keeps T N ∧
      ∀ (d : F) (f f' : LocallyConstant F ℂ_[p]), IsInd p f {x | d⁻¹ * x ∈ N} →
        IsInd p f' {x | (T d)⁻¹ * x ∈ N} → Q f' = Q f) →
    Inv p Q T

def existsStableOpenNormalSubgroup : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F),
    Continuous φ → ∀ N0 : Subgroup F, IsOpen (N0 : Set F) → N0.Normal → ∀ k : ℕ, 0 < k →
      Keeps (φ ^ k : MulAut F) N0 →
      ∃ N : Subgroup F, IsOpen (N : Set F) ∧ N.Normal ∧ N ≤ N0 ∧ Keeps φ N

def tracePullbackInvariant : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p])
    (N : Subgroup F) (j : ℕ) (σ : MulAut F),
    Continuous σ → Continuous σ.symm → Keeps σ N →
    Keeps (φ ^ p ^ j : MulAut F) N →
    (∀ (lam : ContinuousPadicHoms p N) (x y z : N), (y : F) = σ ((φ ^ p ^ j : MulAut F) x) →
      (z : F) = (φ ^ p ^ j : MulAut F) (σ x) → (lam : N → ℚ_[p]) y = (lam : N → ℚ_[p]) z) →
    ∀ D : Module.End ℚ_[p] (ContinuousPadicHoms p N), IsWeightEndomorphism p φ E N j D →
      (∀ D' : Module.End ℚ_[p] (ContinuousPadicHoms p N), IsWeightEndomorphism p φ E N j D' → D' = D) →
    ∀ d : F, (∀ x ∈ N, d * x * d⁻¹ ∈ N) → ∀ c c' : Module.End ℚ_[p] (ContinuousPadicHoms p N),
      IsConjugationEndomorphism p N d c → IsConjugationEndomorphism p N (σ d) c' →
      LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c') =
        LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c)

def cosetInvariantUnderAut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (Q : Dist p F),
    D1_Cut p → C1_Cut p → CoreAb p φ E → Pin p φ E m Q →
    ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → Keeps φ N →
      ∀ (d : F) (f f' : LocallyConstant F ℂ_[p]), IsInd p f {x | d⁻¹ * x ∈ N} →
        IsInd p f' {x | (φ d)⁻¹ * x ∈ N} → Q f' = Q f

def cosetInvariantUnderConj : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (Q : Dist p F),
    D1_Cut p → C1_Cut p → CoreAb p φ E → Pin p φ E m Q →
    ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal →
      ∀ (g d : F) (f f' : LocallyConstant F ℂ_[p]), IsInd p f {x | d⁻¹ * x ∈ N} →
        IsInd p f' {x | (g * d * g⁻¹)⁻¹ * x ∈ N} → Q f' = Q f

end
end AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance

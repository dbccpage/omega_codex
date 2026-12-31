import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.SupportStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def homCyclotomicEquivariance : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ f : F → ℤ_[p], IsContinuousPadicAddHom p f → ∀ (σ : H0) (u : F),
      f (ρ σ u) = inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * f u

def actionTrivialModLevelSubgroup : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ (N : ℕ) (σ : H0), (p : ℤ_[p]) ^ N ∣ inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) - 1 →
      ∀ u : F, ρ σ u * u⁻¹ ∈ zmodPrimePowHomKernel p F N

def crossedHomVanishingDivisibility : Prop :=
  ∀ (n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (x y : F), isFreeProPOnPair p F x y →
    ∀ (ω : AddChar (ZMod (p ^ (2 * n))) ℂ_[p]), ω.IsPrimitive →
    ∀ (δ : F →* Multiplicative (ZMod (p ^ (2 * n)))), IsLocallyConstant δ →
    ∀ α : F → ℤ_[p], IsContinuousPadicAddHom p α → α x = 1 → α y = 0 →
    ∀ φ : ZMod (p ^ (2 * n)) → F → ℂ_[p],
      (∀ s, Continuous (φ s) ∧
        ∀ u v, φ s (u * v) = φ s u + ω (s * Multiplicative.toAdd (δ u)) * φ s v) →
      (∀ s, φ s x = 1 ∧ φ s y = 0) →
      ∀ v : F, (∀ s : ZMod (p ^ (2 * n)), ¬ p ^ n ∣ s.val → φ s v = 0) →
        (p : ℤ_[p]) ^ n ∣ α v

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights

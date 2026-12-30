import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.W

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights

def existsFreeProPRankTwo (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
    (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (x y : F),
    isFreeProPOnPair p F x y

def wholeGroupWeightOne (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F),
    p ≠ 2 → isFreeProPOnPair p F x y → isCuspMarkedAction p H0 F ρ x y →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : zmodPrimePowHomKernel p F 0 → ℂ_[p]),
      IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → φ ≠ 0 → isCyclotomicEigenHom p ρ (zmodPrimePowHomKernel p F 0) H k φ → k = 1

def hodgeTateWeightsLevelZero (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : zmodPrimePowHomKernel p F 0 → ℂ_[p]),
      IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → φ ≠ 0 → isCyclotomicEigenHom p ρ (zmodPrimePowHomKernel p F 0) H k φ →
        k = 0 ∨ k = 1

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.W

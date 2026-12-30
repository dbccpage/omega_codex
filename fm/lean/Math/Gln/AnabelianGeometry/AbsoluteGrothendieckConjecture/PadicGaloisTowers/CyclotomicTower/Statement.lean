import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheoremInstance.GaloisHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Statement

namespace AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable (p : ℕ) [Fact p.Prime]

noncomputable def cyclotomicLayer (ζ : ℂ_[p]) : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
  IntermediateField.adjoin (completedMaxUnramified p) {ζ}

def normRootOfUnitySubOne : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ m) →
    ‖ζ - 1‖ ^ Nat.totient (p ^ m) = (p : ℝ)⁻¹

def cyclotomicLayerDegree : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ m) →
    FiniteDimensional (completedMaxUnramified p) (cyclotomicLayer p ζ) ∧
    Module.finrank (completedMaxUnramified p) (cyclotomicLayer p ζ) = Nat.totient (p ^ m)

def cyclotomicLayerCoefficients : Prop :=
  ∀ m j : ℕ, 1 ≤ j → j ≤ m → ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ m) →
    (∀ y ∈ cyclotomicLayer p ζ, ∃ a : Fin (p ^ (m - j)) → ℂ_[p],
      (∀ i, a i ∈ cyclotomicLayer p (ζ ^ p ^ (m - j))) ∧ y = ∑ i : Fin (p ^ (m - j)), ζ ^ (i : ℕ) * a i) ∧
    (∀ a : Fin (p ^ (m - j)) → ℂ_[p], (∀ i, a i ∈ cyclotomicLayer p (ζ ^ p ^ (m - j))) →
      ∀ i, ‖a i‖ ≤ p * ‖∑ k : Fin (p ^ (m - j)), ζ ^ (k : ℕ) * a k‖)

def cyclotomicCharacterSurjectiveMod : Prop :=
  ∀ (m : ℕ) (u : ℤ_[p]ˣ), ∃ σ : padicInertiaSubgroup p,
    PadicInt.toZModPow m (inertiaCyclotomicChar p σ : ℤ_[p]) = PadicInt.toZModPow m (u : ℤ_[p])

def cyclotomicTowerOfCompatibleRoots : Prop :=
  ∀ ζ : ℕ → ℂ_[p], (∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) → (∀ j, ζ (j + 1) ^ p = ζ j) →
    AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.isCyclotomicPowerBasisTower p ζ

def cyclotomicTowerProperties : Prop :=
  normRootOfUnitySubOne p ∧ cyclotomicLayerDegree p ∧ cyclotomicLayerCoefficients p ∧ cyclotomicTowerOfCompatibleRoots p ∧
  (AbsoluteGrothendieck.PadicGaloisTowers.Gal.galoisAutInducedByInertia p → cyclotomicCharacterSurjectiveMod p)

end AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂

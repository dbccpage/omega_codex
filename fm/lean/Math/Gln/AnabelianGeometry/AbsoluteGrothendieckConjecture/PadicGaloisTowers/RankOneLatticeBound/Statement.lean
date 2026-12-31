import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.SingleRepresentationInvariance.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.RankOneBase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.DiscreteNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.Statement

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable (p : ℕ) [Fact p.Prime]

def openSubgroupContainsFixer : Prop :=
  ∀ U : Subgroup (padicInertiaSubgroup p), IsOpen (U : Set (padicInertiaSubgroup p)) →
    ∃ M : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) M ∧
      (∀ σ : padicInertiaSubgroup p, ∀ y ∈ M, σ • y ∈ M) ∧
      ∀ σ : padicInertiaSubgroup p, (∀ y ∈ M, σ • y = y) → σ ∈ U

open Classical in
def independenceOfCharactersDualFamily : Prop :=
  ∀ (M : IntermediateField (completedMaxUnramified p) ℂ_[p]) (r : ℕ) (b : Module.Basis (Fin r) (completedMaxUnramified p) M)
    (V : Finset (Fin r → ℂ_[p])), (∀ v ∈ V, ∃ σ : padicInertiaSubgroup p, ∀ i, v i = σ • ((b i : M) : ℂ_[p])) →
    ∀ v₀ ∈ V, ∃ l : Fin r → ℂ_[p], ∀ v ∈ V, ∑ i, l i * v i = if v = v₀ then 1 else 0

def compatibleRootsOfUnityExist₂ : Prop :=
  ∃ ζ : ℕ → ℂ_[p], (∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) ∧ ∀ j, ζ (j + 1) ^ p = ζ j

def fixesRootOfUnityIff : Prop :=
  ∀ (m : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ m) → ∀ σ : padicInertiaSubgroup p,
    σ • ζ = ζ ↔ ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))

def tateBoundRankOneLattice : Prop :=
  ∀ T2 : unramifiedDiscreteProps p, 3 ≤ p → AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia p → AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots p →
    AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicCharacterSurjectiveMod p → AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerOfCompatibleRoots p → AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.twistedOperatorLowerBound p →
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.rankOneBase (galoisDataOfUnramifiedDiscrete T2))

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup

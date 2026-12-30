import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Statement

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable (p : ℕ) [Fact p.Prime]

def axApproximationFiniteExtension : Prop :=
  AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia p → AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots p →
    ∀ F : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) F →
      ∀ (o : ℂ_[p]) (ε : ℝ), 0 < ε →
        (∀ σ : padicInertiaSubgroup p, (∀ y ∈ F, σ • y = y) → ‖σ • o - o‖ ≤ ε) →
        ∃ x ∈ F, ‖o - x‖ ≤ (p : ℝ) ^ 2 * ε

def tateBoundReduction : Prop :=
  3 ≤ p → AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia p → AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots p →
    AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicCharacterSurjectiveMod p → AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerOfCompatibleRoots p → AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.twistedOperatorLowerBound p →
    ∀ U : Subgroup (padicInertiaSubgroup p), IsOpen (U : Set (padicInertiaSubgroup p)) → ∃ cT : ℝ,
      ∀ (ν : ℕ) (o : ℂ_[p]) (ε : ℝ),
        (∀ σ ∈ U, ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
          ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) * σ • o - o‖ ≤ ε) →
        ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

namespace AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

def residueFieldApproximation (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ E : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) E →
    ∀ z ∈ E, ‖z‖ ≤ 1 → ∃ x ∈ completedMaxUnramified p, ‖z - x‖ < 1

def normPowFinrankMemValueGroup (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ E : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) E →
    ∀ z ∈ E, z ≠ 0 → ∃ x ∈ completedMaxUnramified p, x ≠ 0 ∧ ‖z‖ ^ Module.finrank (completedMaxUnramified p) E = ‖x‖

end AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂

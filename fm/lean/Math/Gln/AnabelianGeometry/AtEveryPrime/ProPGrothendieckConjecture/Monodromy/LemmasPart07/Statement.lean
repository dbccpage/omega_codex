import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart07.Statement
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.T
open Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)

def WeightZeroOneKillingOperatorAtEveryPrime : Prop := SO.ForallSurfaceGroupsAtEveryPrime fun p _ Y => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun E _ _ α => ∀ r : E →* padicAbsGaloisGroup p, Continuous r → IsOpen (r.range : Set (padicAbsGaloisGroup p)) → r.ker.map α = MulAut.conj.range → ∃ (A : ℕ) (F : Module.End ℂ_[p] (Y.Q → ℂ_[p])),
  (∀ N l, IsOpenCharacteristicSubgroup N → IsZeroExtendedHom N l → IsZeroExtendedHom N (F l) ∧ (∀ N' ≤ N, IsOpenCharacteristicSubgroup N' → F (Set.indicator N' l) = Set.indicator N' (F l)) ∧ ∀ m ≤ (1 : ℕ), (∀ᶠ e in 𝓝 1, ∀ u ∈ N, l (α e u) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ m * r e • l u) → F l = 0) ∧
  (∀ U : OpenSubgroup Y.Q, ∃ O ≤ U.toSubgroup, IsOpenCharacteristicSubgroup O ∧ ∃ C : ℝ, ∀ n, ∃ N, (∀ y, y ∈ N ↔ y ∈ O ∧ ∀ f : Y.Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) ∧ IsOpenCharacteristicSubgroup N ∧ ∀ l (ρ : ℝ), IsZeroExtendedHom N l → (∀ y, ‖l y‖ ≤ ρ) → ∀ y, ‖F l y‖ ≤ C * p ^ (n * A) * ρ) ∧
  ((∀ (O : OpenSubgroup Y.Q) l, IsZeroExtendedHom O.toSubgroup l → ∃ N ≤ O.toSubgroup, IsOpenCharacteristicSubgroup N ∧ F (Set.indicator N l) = 0) → SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (α ·) r Set.univ)

end ProPGrothendieck.MonodromyTensorLemmas.T

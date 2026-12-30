import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T
open AbsoluteGrothendieck.L0 (Qb)
def RootsOnDisc : Prop := ForAllCuspidalDiscData fun p _ _ T v D ζ U L W s => ∀ (τ : U →* Multiplicative ℤ_[p]) m, v (D s) = 1 → B.IsUnbranchedOverDisc T (τ.ker.map U.subtype) U W → IsLeadApproximation T v D ζ τ m 1 → v m = 1 → HasPowerOrderAt T v D L W s m 0 0 →
  Function.Surjective τ ∧ ∃ κ : Qb p, ‖κ‖ = 1 ∧ ∀ k, ∃ y, Km T ζ τ k y ∧ ∀ ρ w, 0 < ρ → ρ < 1 → LiesOverCircle T W s ρ w → w (y ^ p ^ k - 1 - κ • s) < ρ
end ProPGrothendieck.CurveTowers.W

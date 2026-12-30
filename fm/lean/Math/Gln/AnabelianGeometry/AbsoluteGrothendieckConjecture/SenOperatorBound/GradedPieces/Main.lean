import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.GradedPieces.Multiplication
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {R : ℕ} (Θ : W0 R 4 → W0 R 4 → ℂ_[p])

theorem gr_low_tt (hD : IsDer p Θ) (d : ℕ) : ∀ y, Low p d y → Low p d (tt p Θ y) := by
  induction d with
  | zero => intro y _ w hw; exact absurd hw (Nat.not_lt_zero _)
  | succ d ih =>
    intro y hy
    rw [gr_tt_dec p Θ hD y (hy emptyWord (by simp))]
    refine gr_low_sum p _ fun i => gr_low_add p _ _ ?_ ?_
    · exact gr_low_mono p (by omega) _ (gr_low_mul p _ _ (low_one_tt p Θ hD (gr_X p i)) (gr_low_sh p i y hy))
    · exact gr_low_mono p (by omega) _ (gr_low_mul p _ _ (gr_low_X p i) (ih _ (gr_low_sh p i y hy)))

theorem ev1_tt_of_low_one (hD : IsDer p Θ) (y : W0 R 4 → ℂ_[p]) (hy : Low p 1 y) (φ : Fin R → ℂ_[p]) :
    ev1 p (tt p Θ y) φ = ev1 p y (rt p Θ φ) := by
  rw [gr_tt_dec p Θ hD y (hy emptyWord (by simp)), ev1_sum, ev1_eq_sum_shift p y (rt p Θ φ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ev1_add, ev1_mul0_of_nil0_eq_zero p _ _ (hD.2 _), ev1_mul0_of_nil0_eq_zero p _ _ (gr_low_X p i emptyWord (by simp)),
    ev1_tt_letter, ev1_letter, hD.2, mul_zero, add_zero]

theorem ev2_tt_of_low_two (hD : IsDer p Θ) (y : W0 R 4 → ℂ_[p]) (hy : Low p 2 y) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (tt p Θ y) φ ψ = ev2 p y (rt p Θ φ) ψ + ev2 p y φ (rt p Θ ψ) := by
  rw [gr_tt_dec p Θ hD y (hy emptyWord (by simp)), ev2_sum, ev2_eq_sum_ev1_shift p y (rt p Θ φ) ψ,
    ev2_eq_sum_ev1_shift p y φ (rt p Θ ψ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : Low p 1 (gr_sh p i y) := gr_low_sh p i y hy
  rw [ev2_add₂, ev2_mul0_of_low p _ _ (low_one_tt p Θ hD _) hs,
    ev2_mul0_of_low p _ _ (gr_low_X p i) (gr_low_tt p Θ hD 1 _ hs), ev1_tt_letter, ev1_letter,
    ev1_tt_of_low_one p Θ hD _ hs]

theorem ev3_tt_of_low_three (hD : IsDer p Θ) (y : W0 R 4 → ℂ_[p]) (hy : Low p 3 y) (φ ψ χ : Fin R → ℂ_[p]) :
    ev3 p (tt p Θ y) φ ψ χ =
      ev3 p y (rt p Θ φ) ψ χ + ev3 p y φ (rt p Θ ψ) χ + ev3 p y φ ψ (rt p Θ χ) := by
  rw [gr_tt_dec p Θ hD y (hy emptyWord (by simp)), ev3_sum, ev3_eq_sum_ev2_shift p y (rt p Θ φ) ψ χ,
    ev3_eq_sum_ev2_shift p y φ (rt p Θ ψ) χ, ev3_eq_sum_ev2_shift p y φ ψ (rt p Θ χ), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : Low p 2 (gr_sh p i y) := gr_low_sh p i y hy
  rw [ev3_add, ev3_mul0_of_low p _ _ (low_one_tt p Θ hD _) hs,
    ev3_mul0_of_low p _ _ (gr_low_X p i) (gr_low_tt p Θ hD 2 _ hs), ev1_tt_letter, ev1_letter,
    ev2_tt_of_low_two p Θ hD _ hs]
  ring

theorem ev4_tt_of_low_four (hD : IsDer p Θ) (y : W0 R 4 → ℂ_[p]) (hy : Low p 4 y) (φ ψ χ ω : Fin R → ℂ_[p]) :
    ev4 p (tt p Θ y) φ ψ χ ω = ev4 p y (rt p Θ φ) ψ χ ω + ev4 p y φ (rt p Θ ψ) χ ω +
      ev4 p y φ ψ (rt p Θ χ) ω + ev4 p y φ ψ χ (rt p Θ ω) := by
  rw [gr_tt_dec p Θ hD y (hy emptyWord (by simp)), ev4_sum, ev4_eq_sum_ev3_shift p y (rt p Θ φ) ψ χ ω,
    ev4_eq_sum_ev3_shift p y φ (rt p Θ ψ) χ ω, ev4_eq_sum_ev3_shift p y φ ψ (rt p Θ χ) ω, ev4_eq_sum_ev3_shift p y φ ψ χ (rt p Θ ω),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : Low p 3 (gr_sh p i y) := gr_low_sh p i y hy
  rw [ev4_add, ev4_mul0_of_low p _ _ (low_one_tt p Θ hD _) hs,
    ev4_mul0_of_low p _ _ (gr_low_X p i) (gr_low_tt p Θ hD 3 _ hs), ev1_tt_letter, ev1_letter,
    ev3_tt_of_low_three p Θ hD _ hs]
  ring

end

theorem gr_gr : DerivationOnGradedPieces p := fun _ Θ hD =>
  ⟨gr_tt_one p Θ hD, fun d y hy => gr_low_tt p Θ hD d y hy, fun y φ hy => ev1_tt_of_low_one p Θ hD y hy φ,
    fun y φ ψ hy => ev2_tt_of_low_two p Θ hD y hy φ ψ, fun y φ ψ χ hy => ev3_tt_of_low_three p Θ hD y hy φ ψ χ,
    fun y φ ψ χ ω hy => ev4_tt_of_low_four p Θ hD y hy φ ψ χ ω⟩

end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces

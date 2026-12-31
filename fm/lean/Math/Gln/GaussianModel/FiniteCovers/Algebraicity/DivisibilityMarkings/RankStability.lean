import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.RandomSamples

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

namespace Pretheory.Steady
variable {I : Index} {X : Primes} {T : Theory I X} {D : Div I X} {L w w' u u' η μ ε G : I.K} {n : I.N}
  (h : T.Steady D L w u η μ ε G n) (hL : L.Large)
include h hL

theorem within : D.Within (L + 1) :=
  ⟨fun p k => hL.mono (PrimeSet.le_log hL (h.subset p k)), fun p k => by linarith [PrimeSet.log_le hL (h.subset p k)]⟩

theorem rank_le (pos : 0 < n) : (1 - ε) * μ ≤ L + 1 :=
  le_of_mul_le_mul_left (h.mul_le_sum.trans (n.sum_le fun _ _ => T.reward_le _ _ _ fun p k => by linarith [PrimeSet.log_le hL k]))
    (N.val_pos.2 pos)

variable (wide : (L + 1) ^ 10 ≤ w) (hε : ε ≤ 2⁻¹)
include hε

theorem inv_le : (L + 1)⁻¹ ≤ u := (inv_anti₀ two_pos (by linarith [hL.one_le])).trans (by linarith [h.le_level])

include wide

theorem corank_le' (hw : w ≤ w') (hu : u < u') (ξ) : T.corank D.B w' ξ u' ≤ μ :=
  (T.corank_le (h.within hL) wide (h.inv_le hL hε) hw hu 0 ξ).trans (h.corank_le 0)

theorem le_corank (pos : 0 < n) (hw : w' ∈ Set.Icc w ((1 + η) * w)) (hu : u' ∈ Set.Ico u (u + η)) (ξ) :
    (1 - ε) * μ ≤ T.corank D.B w' ξ u' :=
  le_of_mul_le_mul_left (h.mul_le_sum.trans (n.sum_le fun _ _ => (T.reward_le_gap _ _ _ (T.piece_le_β ..)).trans <|
    (T.gap_piece ..).trans_le (T.corank_le (h.within hL) (wide.trans hw.1) ((h.inv_le hL hε).trans hu.1) hw.2 hu.2 _ _)))
    (N.val_pos.2 pos)

end Pretheory.Steady
end FiniteCoverTheory.DivisibilityMarkings

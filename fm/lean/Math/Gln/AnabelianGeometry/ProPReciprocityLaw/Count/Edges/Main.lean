import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Remez
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Traces

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count
open Edges

theorem edgesAreIndependent : EdgesAreIndependent := by
  intro l _ κ g r n d Ω M f V _ R i centre hr hc hR hM hdense
  by_contra! h
  obtain ⟨t, ht⟩ : ∃ t, Nat.card {v // centre v ≠ v} * (r ^ 2 - 1) = t + d + 1 := by
    obtain ⟨t, -, ht⟩ := h 1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt ht
    exact ⟨t + k, by omega⟩
  obtain ⟨Θ, lower⟩ := card_le_of_hasRank (by omega) hR hdense
  obtain ⟨C, upper⟩ := hasRank_pureTensor (t := t) hM κ (fun v : Edge centre => R v)
    (fun v => i (centre v)) (fun v => i v) (fun c => by
      obtain ⟨t', ⟨T, hT, h⟩, ht'⟩ := h c
      exact ⟨T, by omega, fun v => by
        simpa only [Summand.conj_incl, Summand.conj_proj, Matrix.map_mul] using h v v.2⟩) Θ
  obtain ⟨N, hN⟩ := exists_gt (C * (t + d + 1) ^ (t + d))
  obtain ⟨e, s, hs⟩ := exists_linearIndependent ℂ_[l] (by omega) hc ht N
  refine (lower _ _ e _ s hs (upper _ e (Nat.mul_pos (by omega) (by omega)))).not_gt ?_
  calc C * ((t + d + 1) * N + 1) ^ (t + d) ≤ C * ((t + d + 1) * (N + 1)) ^ (t + d) := by
        gcongr
        nlinarith
    _ = C * (t + d + 1) ^ (t + d) * (N + 1) ^ (t + d) := by rw [mul_pow, mul_assoc]
    _ < (N + 1) * (N + 1) ^ (t + d) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := by simp [pow_succ']

end MainClauses.AnabelianReciprocity.ProP.Count

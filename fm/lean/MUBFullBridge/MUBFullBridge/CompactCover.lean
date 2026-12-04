import MUBFullBridge.CompactCoverData
import MUBFullBridge.CompactCoverGluing
import MUBFullBridge.QuaternionicBridge

/-!
# Gluing the equal-sign circle certificate

The task is to select a deposited cubic interval at any unit phase for any of the
four equal-sign component labels. The comparison class consists of the East and
West parameterizations on the closed interval. Cost counts deposited cells and
sums to 40,922. The inequalities proved here concern the stored scalar bounds.
-/
namespace MUBFullBridge.CompactCover
open MUBFullBridge.QuaternionicBridge

noncomputable section

/-- Decode a shifted parameter coordinate, including the two outer endpoints. -/
def parameter (i : Nat) : ℝ := (i : ℝ) / 16384 - 1

/-- Every real parameter between the outer endpoints belongs to a checked row
in the specified cover. This applies at each seam and at both outer endpoints. -/
theorem Cover.covers {a b n p : Nat} (tree : Cover a b n p) (t : ℝ)
    (ha : parameter a ≤ t) (hb : t ≤ parameter b) :
    ∃ r ∈ tree.rows, r.valid = true ∧ parameter r.lo ≤ t ∧ t ≤ parameter r.hi :=
  tree.locate (fun i => parameter i ≤ t) (fun i => t ≤ parameter i)
    (fun i => le_total t (parameter i)) ha hb

/-- Arc labels use the Rust order: `false` means sign +1 and `true` means sign −1. -/
def arcFor (l : Fin 2) (negative : Bool) (chart : CayleyChart) :
    Σ n p : Nat, Cover 0 32768 n p :=
  match l.val, negative, chart with
  | 0, false, .east => ⟨_, _, l0PosEast⟩
  | 0, false, .west => ⟨_, _, l0PosWest⟩
  | 0, true, .east => ⟨_, _, l0NegEast⟩
  | 0, true, .west => ⟨_, _, l0NegWest⟩
  | _, false, .east => ⟨_, _, l1PosEast⟩
  | _, false, .west => ⟨_, _, l1PosWest⟩
  | _, true, .east => ⟨_, _, l1NegEast⟩
  | _, true, .west => ⟨_, _, l1NegWest⟩

/-- For every unit phase and component, select a deposited row on the appropriate
chart; both the arithmetic checks and closed-cell membership hold for this row. -/
theorem unit_phase_has_checked_row (l : Fin 2) (negative : Bool) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ (chart : CayleyChart) (t : ℝ) (r : Row),
      t ∈ Set.Icc (-1 : ℝ) 1 ∧ cayley chart t = u ∧
      r ∈ (arcFor l negative chart).2.2.rows ∧ r.valid = true ∧
      t ∈ Set.Icc (parameter r.lo) (parameter r.hi) := by
  obtain ⟨chart, t, ht, he⟩ := cayley_surjective u hu
  have ha : parameter 0 ≤ t := by simpa [parameter] using ht.1
  have hb : t ≤ parameter 32768 := by norm_num [parameter]; exact ht.2
  obtain ⟨r, hr, hv, hlo, hhi⟩ := (arcFor l negative chart).2.2.covers t ha hb
  exact ⟨chart, t, r, ht, he, hr, hv, hlo, hhi⟩

/-- The numerical upper bound belongs to the row itself, normalized at scale 10¹⁴. -/
theorem Row.cubic_bound {r : Row} (hr : r.valid = true) :
    (r.cube : ℝ) / 100000000000000 < 1 / 8 := by
  have h : 8 * r.cube < 100000000000000 := r.cubic_lt_eighth_scaled hr
  have h' : 8 * (r.cube : ℝ) < 100000000000000 := by exact_mod_cast h
  linarith

/-- On every deposited row the auxiliary upper estimate evaluated at coordinate
norm two fails the strict comparison required by the earlier narrow-interval theorem. -/
theorem deposited_coarse_bound_fails (l : Fin 2) (negative : Bool) (chart : CayleyChart)
    {r : Row} (hm : r ∈ (arcFor l negative chart).2.2.rows) :
    (1 / 8 : ℝ) ≤ (r.z2 : ℝ) / 100000000000000^2 := by
  have h := (Row.coarse_at_least_eighth_scaled ((arcFor l negative chart).2.2.valid_of_mem hm))
  have h' : (100000000000000 : ℝ)^2 ≤ 8 * (r.z2 : ℝ) := by
    exact_mod_cast (show 100000000000000^2 ≤ 8*r.z2 from h)
  linarith

/-- Convert the integer checks into the normalized real trace comparison. -/
theorem Row.real_trace_terms {r : Row} (hr : r.valid = true) :
    0 < 1 - ((r.dT : ℝ) / 100000000000000 : ℝ) * ((r.z : ℝ) / 100000000000000 : ℝ) ∧
    ((r.z : ℝ) / 100000000000000 : ℝ)^3 *
      ((r.remE : ℝ) / 100000000000000 + ((r.normL : ℝ) / 100000000000000) * ((r.dQ : ℝ) / 100000000000000)) <
    (1 - ((r.dT : ℝ) / 100000000000000 : ℝ) * ((r.z : ℝ) / 100000000000000 : ℝ))^3 := by
  obtain ⟨hp, hu, hc⟩ := Row.trace_terms hr
  have hd := Nat.sub_pos_of_lt hp
  have hs := hu.trans_lt (Nat.mul_lt_mul_of_pos_right hc (pow_pos hd 3))
  have hp' : (r.dT : ℝ) * r.z < (scale : ℝ)^2 := by exact_mod_cast hp
  have hs' : (r.z : ℝ)^3 * (r.remE * (scale : ℝ) + (r.normL : ℝ) * r.dQ) * (scale : ℝ)^2 <
      (scale : ℝ) * ((↑(scale^2 - r.dT*r.z) : ℝ))^3 := by exact_mod_cast hs
  rw [Nat.cast_sub hp.le, Nat.cast_pow, Nat.cast_mul] at hs'
  norm_num [scale] at hp' hs'
  constructor
  · nlinarith only [hp']
  · nlinarith only [hs']

/-- Obtain a contradiction for an actual normalized ray from the coordinate,
operator, trace, quadratic and cubic witness estimates at that cell. All five
use the scale fixed in the deposit. -/
theorem Row.exclude_normalized_ray {r : Row} (hr : r.valid = true)
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (v : RayVector) (hv : Normalized v) (z : E) (q : P)
    (T : E →L[ℂ] ℂ) (L : E →L[ℂ] (P →L[ℂ] ℂ))
    (hz : ‖z‖ ≤ (r.z : ℝ) / 100000000000000)
    (hL : ‖L‖ ≤ (r.normL : ℝ) / 100000000000000)
    (htrace : ‖(∑ i : Fin 6, rayMinor v (.inl i) (.inr i)) - T z‖ ≤
      ((r.dT : ℝ) / 100000000000000) * ‖z‖)
    (hquad : ‖q‖ ≤ ((r.dQ : ℝ) / 100000000000000) * ‖z‖^2)
    (hresidual : ‖(T z)^3 - L z q‖ ≤ ((r.remE : ℝ) / 100000000000000) * ‖z‖^3) : False :=
  compact_ray_trace_exclusion v hv z q T L (by positivity) (by positivity) (by positivity)
    hz hL htrace hquad hresidual (Row.real_trace_terms hr).1 (Row.real_trace_terms hr).2

end
end MUBFullBridge.CompactCover

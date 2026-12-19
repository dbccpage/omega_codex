/-!
# GR090: Regge deficit bookkeeping, decoupled from cochain curvature

Metric deficit needs declared angles: in exact units of `π`,
`deficit = 2 - Σ (θ/π)` at an interior vertex/hinge.  This module proves
only the finite counting identity behind Gauss–Bonnet for a triangulated
closed surface, from declared counting hypotheses:

  `Σ_v deficit_v = 2V - F`   (each face's angles sum to `π`, coeff `1`)
  `3F = 2E`                  (each edge in two faces)
  hence `Σ_v deficit_v = 2χ`, `χ = V - E + F`  (coeff of `π`; `2πχ` total).

It does NOT identify deficit with additive cochain curvature `d1 δ`
(PO-035 R03 fence / OBL-R03-01), asserts no geometric realizability of
declared angles, and derives no continuum or GR statement.  Distinct
from `GR002.ReggeDeficit` (hex-disk boundary turning) and
`GR002.ReggeFiniteAction` (action sums): this is the closed-surface
counting identity.  Core Lean only, exact `Rat`.  AuthorityEffect: None.
-/

namespace GR090.ReggeGaussBonnet

/-- Deficit at one vertex, coefficient of `π`, from declared angle sum. -/
def deficit (angleSumCoeff : Rat) : Rat := 2 - angleSumCoeff

theorem flat_vertex_deficit_zero : deficit 2 = 0 := by dsimp [deficit]; grind

/-- Six equilateral triangles (`θ = π/3` each) are flat. -/
theorem six_equilateral_flat : deficit (6 * (1 / 3)) = 0 := by
  dsimp [deficit]; grind

/-- Counting identity: total deficit `= 2V - F` given that the declared
face angles sum (over all vertices) to `F` in `π` units. -/
theorem total_deficit_eq (V F : Nat) (totalAngleCoeff : Rat)
    (hfaces : totalAngleCoeff = F) :
    (V : Rat) * 2 - totalAngleCoeff = 2 * V - F := by
  rw [hfaces]; grind

/-- Gauss–Bonnet counting: with `3F = 2E`, `2V - F = 2(V - E + F)`. -/
theorem gauss_bonnet_counting (V E F : Nat) (h : 3 * F = 2 * E) :
    (2 * (V : Rat) - F) = 2 * ((V : Rat) - E + F) := by
  have h' : (3 : Rat) * F = 2 * E := by
    have hc := congrArg (fun n : Nat => (n : Rat)) h
    simpa using hc
  grind

/-- Regular triangulations of the sphere: total deficit coeff `4 = 2χ`. -/
theorem tetrahedron_total : 4 * deficit (3 * (1 / 3)) = 4 := by
  dsimp [deficit]; grind

theorem octahedron_total : 6 * deficit (4 * (1 / 3)) = 4 := by
  dsimp [deficit]; grind

theorem icosahedron_total : 12 * deficit (5 * (1 / 3)) = 4 := by
  dsimp [deficit]; grind

/-- Decoupling witness (finite): additive triangle curvature can be `1`
while a declared-angle deficit is `0`; the two quantities are different
data.  Any bridge between them needs extra geometric hypotheses
(OBL-R03-03), which are not supplied here. -/
theorem curvature_deficit_decoupled :
    ∃ curvature deficitCoeff : Rat, curvature = 1 ∧ deficitCoeff = 0 ∧
      curvature ≠ deficitCoeff := by
  exact ⟨1, deficit (6 * (1 / 3)), rfl, six_equilateral_flat, by
    rw [six_equilateral_flat]; grind⟩

end GR090.ReggeGaussBonnet

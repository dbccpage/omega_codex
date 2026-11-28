/-!
# Regge Deficit vs. Boundary Turning on Equilateral Triangulations

Separates the interior deficit angle `2π - ∑θ` (which vanishes at `k = 6`
equilateral triangles) from the boundary turning angle `π - ∑θ` (which sums
to `2π` on a flat hexagonal disk or rhombus wall independently of mesh radius `R`).

The naive `6 + 18R` / `2π + 6πR` count arises only when applying the interior
`2π - ∑θ` formula at boundary vertices, which manufactures an extra `π` at every
straight boundary vertex; those declarations are explicitly labeled
`naive_2pi_boundary_artifact_*`.
-/

namespace GR002.ReggeDeficit

def interior_deficit (pi : Rat) (k : Nat) : Rat :=
  2 * pi - (k : Rat) * (pi / 3)

def boundary_turning (pi : Rat) (k : Nat) : Rat :=
  pi - (k : Rat) * (pi / 3)

def hex_disk_interior_deficit_total (pi : Rat) (n_int : Nat) : Rat :=
  (n_int : Rat) * interior_deficit pi 6

def hex_disk_boundary_turning_total (pi : Rat) (R : Nat) : Rat :=
  6 * boundary_turning pi 2 + ((6 * (R - 1) : Nat) : Rat) * boundary_turning pi 3

def hex_disk_turning_units (R : Nat) : Nat :=
  6 * (3 - 2) + 6 * (R - 1) * (3 - 3)

def rhombus_wall_boundary_turning (pi : Rat) (n_straight : Nat) : Rat :=
  2 * boundary_turning pi 1 + 2 * boundary_turning pi 2 +
    (n_straight : Rat) * boundary_turning pi 3

theorem interior_equilateral_deficit_zero (pi : Rat) :
    interior_deficit pi 6 = 0 := by
  dsimp [interior_deficit]
  grind

theorem hex_disk_interior_deficit_vanishes (pi : Rat) (n_int : Nat) :
    hex_disk_interior_deficit_total pi n_int = 0 := by
  dsimp [hex_disk_interior_deficit_total, interior_deficit]
  grind

theorem boundary_corner_turning_value (pi : Rat) :
    boundary_turning pi 2 = pi / 3 := by
  dsimp [boundary_turning]
  grind

theorem boundary_straight_edge_turning_zero (pi : Rat) :
    boundary_turning pi 3 = 0 := by
  dsimp [boundary_turning]
  grind

theorem hex_disk_turning_units_constant (R : Nat) :
    hex_disk_turning_units R = 6 := rfl

theorem hex_disk_total_turning_eq_two_pi (pi : Rat) (R : Nat) :
    hex_disk_boundary_turning_total pi R = 2 * pi := by
  dsimp [hex_disk_boundary_turning_total, boundary_turning]
  grind

theorem rhombus_wall_turning_eq_two_pi (pi : Rat) (n_straight : Nat) :
    rhombus_wall_boundary_turning pi n_straight = 2 * pi := by
  dsimp [rhombus_wall_boundary_turning, boundary_turning]
  grind

/-! ### Explicit Boundary Artifact (`2π - ∑θ` misapplied to boundary vertices) -/

def naive_2pi_boundary_corner_units : Nat := 6 * 4

def naive_2pi_boundary_edge_units (R : Nat) : Nat := 6 * (R - 1) * 3

def naive_2pi_boundary_artifact_units (R : Nat) : Nat :=
  naive_2pi_boundary_corner_units + naive_2pi_boundary_edge_units R

def naive_2pi_boundary_artifact_deficit (pi : Rat) (R : Nat) : Rat :=
  (naive_2pi_boundary_artifact_units R : Rat) * (pi / 3)

theorem naive_2pi_boundary_artifact_units_formula (R : Nat) (hR : R ≥ 1) :
    naive_2pi_boundary_artifact_units R = 6 + 18 * R := by
  dsimp [naive_2pi_boundary_artifact_units, naive_2pi_boundary_corner_units,
    naive_2pi_boundary_edge_units]
  cases R with
  | zero => omega
  | succ n => omega

theorem naive_2pi_boundary_artifact_units_strictly_increasing (R : Nat) (hR : R ≥ 1) :
    naive_2pi_boundary_artifact_units (R + 1) > naive_2pi_boundary_artifact_units R := by
  rw [naive_2pi_boundary_artifact_units_formula R hR,
    naive_2pi_boundary_artifact_units_formula (R + 1) (by omega)]
  omega

theorem naive_2pi_boundary_artifact_deficit_formula (pi : Rat) (R : Nat) (hR : R ≥ 1) :
    naive_2pi_boundary_artifact_deficit pi R = 2 * pi + 6 * pi * (R : Rat) := by
  rw [naive_2pi_boundary_artifact_deficit,
    naive_2pi_boundary_artifact_units_formula R hR]
  grind

theorem naive_minus_turning_spurious_excess (pi : Rat) (R : Nat) (hR : R ≥ 1) :
    naive_2pi_boundary_artifact_deficit pi R - hex_disk_boundary_turning_total pi R =
      6 * pi * (R : Rat) := by
  rw [naive_2pi_boundary_artifact_deficit_formula pi R hR,
    hex_disk_total_turning_eq_two_pi]
  grind

end GR002.ReggeDeficit

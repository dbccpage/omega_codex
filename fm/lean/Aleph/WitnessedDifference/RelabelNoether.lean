import WitnessedDifference.PathSum

/-!
A finite Noether statement for one relabelling symmetry (DER-348).

Configurations are any type. A cost assigns an integer to each step. A relabelling `s`
with inverse `t` that keeps every step cost keeps the action of every path (`action_kept`,
by `total_kept` of DER-343). The charge of a step `u → v` is the cost with the far end
moved forward by `s` minus the cost with it moved back by `t`. A middle configuration is
stationary for the relabelling exactly when the charge of the step into it equals the
charge of the step out of it, so along a path whose interior configurations are all
stationary every step carries the same charge.

Supplied, not derived: the cost and the relabelling with its inverse. "Stationary" means
only that moving the middle configuration forward and back along the relabelling gives the
same two-step cost; no other variation is considered. No phase, no amplitude and no limit
is used or stated.
-/

namespace WitnessedDifference.RelabelNoether

open WitnessedDifference WitnessedDifference.FinitePath WitnessedDifference.PathAction
open WitnessedDifference.PathSum

universe u

variable {V : Type u}

/-- A relabelling `s` of the configurations with inverse `t` that keeps every per-step
cost. By `total_kept` of DER-343 it then keeps the action of every path. -/
structure Symmetry (L : V → V → Int) (s t : V → V) : Prop where
  left : ∀ x, t (s x) = x
  right : ∀ x, s (t x) = x
  keep : ∀ x y, L (s x) (s y) = L x y

/-- The cost of the two steps `x0 → x → x2`. -/
def twoStepCost (L : V → V → Int) (x0 x x2 : V) : Int := L x0 x + L x x2

/-- The count carried by the step `u → v`: the cost with the far end moved forward by the
relabelling, minus the cost with it moved back. -/
def charge (L : V → V → Int) (s t : V → V) (u v : V) : Int := L u (s v) - L u (t v)

/-- The middle configuration is stationary for the relabelling: moving it forward and
moving it back give the same two-step cost. -/
def StationaryAt (L : V → V → Int) (s t : V → V) (x0 x x2 : V) : Prop :=
  twoStepCost L x0 (s x) x2 = twoStepCost L x0 (t x) x2

/-! ### The symmetry keeps the action of every path -/

local instance intAdd : AddMonoid Int where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero

/-- The relabelling as a map of paths over the full step relation. -/
def relabel (s : V → V) : Relabel (Full V) (Full V) where
  on := s
  step := fun _ => trivial

/-- A symmetry keeps the action of every path of TFQ-0550 over the full step relation. -/
theorem action_kept {L : V → V → Int} {s t : V → V} (S : Symmetry L s t) {a b : V}
    (p : FinitePath (Full V) a b) :
    duration (fun {x y} (_ : Full V x y) => L x y) (push (relabel s) p) =
      duration (fun {x y} (_ : Full V x y) => L x y) p :=
  total_kept (relabel s) (fun {x y} (_ : Full V x y) => L x y) (fun {a b} _ => S.keep a b) p

theorem keep_inverse {L : V → V → Int} {s t : V → V} (S : Symmetry L s t) (x y : V) :
    L (t x) (t y) = L x y := by
  have h := S.keep (t x) (t y)
  rw [S.right, S.right] at h
  exact h.symm

/-- The odd part of the variation of the middle configuration is the charge of the step
before minus the charge of the step after. -/
theorem odd_variation {L : V → V → Int} {s t : V → V} (S : Symmetry L s t) (x0 x x2 : V) :
    twoStepCost L x0 (s x) x2 - twoStepCost L x0 (t x) x2 =
      charge L s t x0 x - charge L s t x x2 := by
  have a : L (s x) x2 = L x (t x2) := by
    have h := S.keep x (t x2)
    rw [S.right] at h
    exact h
  have b : L (t x) x2 = L x (s x2) := by
    have h := keep_inverse S x (s x2)
    rw [S.left] at h
    exact h
  unfold twoStepCost charge
  rw [a, b]
  omega

/-- Noether, at one configuration: it is stationary for the relabelling exactly when the
charge of the step into it equals the charge of the step out of it. -/
theorem stationary_iff_charge_kept {L : V → V → Int} {s t : V → V} (S : Symmetry L s t)
    (x0 x x2 : V) :
    StationaryAt L s t x0 x x2 ↔ charge L s t x0 x = charge L s t x x2 := by
  have h := odd_variation S x0 x x2
  unfold StationaryAt
  constructor <;> intro e <;> omega

/-- Noether, along a path: if every interior configuration of `p 0, …, p (n + 1)` is
stationary, every step carries the charge of the first step. -/
theorem charge_conserved {L : V → V → Int} {s t : V → V} (S : Symmetry L s t)
    (p : Nat → V) (n : Nat)
    (stat : ∀ i, i < n → StationaryAt L s t (p i) (p (i + 1)) (p (i + 2))) :
    ∀ i, i ≤ n → charge L s t (p i) (p (i + 1)) = charge L s t (p 0) (p 1) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      have step := (stationary_iff_charge_kept S (p i) (p (i + 1)) (p (i + 2))).mp
        (stat i (by omega))
      rw [← step]
      exact ih (by omega)

/-- A relabelling that is its own inverse carries no charge. -/
theorem involution_charge_zero (L : V → V → Int) (s : V → V) (u v : V) :
    charge L s s u v = 0 := by
  unfold charge
  omega

/-! ### The shift of the integers and the quadratic cost -/

def quad (a : Int) (x y : Int) : Int := a * ((y - x) * (y - x))

theorem shift_symmetry (a : Int) : Symmetry (quad a) (fun x => x + 1) (fun x => x - 1) where
  left := by intro x; show x + 1 - 1 = x; omega
  right := by intro x; show x - 1 + 1 = x; omega
  keep := by
    intro x y
    show a * ((y + 1 - (x + 1)) * (y + 1 - (x + 1))) = a * ((y - x) * (y - x))
    have e : y + 1 - (x + 1) = y - x := by omega
    rw [e]

/-- For the quadratic cost the charge of a step is `4 a` times the step. -/
theorem quad_charge (a u v : Int) :
    charge (quad a) (fun x => x + 1) (fun x => x - 1) u v =
      (a * (v - u) + a * (v - u)) + (a * (v - u) + a * (v - u)) := by
  show a * ((v + 1 - u) * (v + 1 - u)) - a * ((v - 1 - u) * (v - 1 - u)) = _
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_comm]
  omega

/-- For the quadratic cost with `a ≠ 0`, a path whose interior configurations are all
stationary has equal steps: the step is the conserved count. -/
theorem quad_stationary_has_equal_steps (a : Int) (ha : a ≠ 0) (p : Nat → Int) (n : Nat)
    (stat : ∀ i, i < n →
      StationaryAt (quad a) (fun x => x + 1) (fun x => x - 1) (p i) (p (i + 1)) (p (i + 2))) :
    ∀ i, i ≤ n → p (i + 1) - p i = p 1 - p 0 := by
  intro i hi
  have c := charge_conserved (shift_symmetry a) p n stat i hi
  rw [quad_charge, quad_charge] at c
  have e : a * (p (i + 1) - p i) = a * (p 1 - p 0) := by omega
  exact Int.eq_of_mul_eq_mul_left ha e

/-! ### The symmetry is needed -/

/-- The cost `x * y` is not kept by the shift. A configuration can be stationary for the
shift while the charge changes across it. -/
theorem needs_symmetry :
    StationaryAt (fun x y : Int => x * y) (fun x => x + 1) (fun x => x - 1) 1 5 (-1) ∧
    charge (fun x y : Int => x * y) (fun x => x + 1) (fun x => x - 1) 1 5 ≠
      charge (fun x y : Int => x * y) (fun x => x + 1) (fun x => x - 1) 5 (-1) := by
  refine ⟨by unfold StationaryAt twoStepCost; decide, by unfold charge; decide⟩

end WitnessedDifference.RelabelNoether

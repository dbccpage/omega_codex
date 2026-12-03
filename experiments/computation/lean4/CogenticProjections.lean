import Std

namespace ComputationReview.CogenticProjections

def cubic (x : Nat) : Nat := x * (x*x + 2) % 5

def character (x : Nat) : Int :=
  if x % 5 = 0 then 0
  else if (List.range 5).any (fun a => a*a % 5 == x % 5) then 1 else -1

def characterSum (f : Nat → Nat) := ((List.range 5).map (fun x => character (f x))).sum

theorem same_base_roots : ∀ x : Fin 5, cubic x = 0 ↔ x.val = 0 := by decide

theorem different_character_sums :
    characterSum cubic = -4 ∧ characterSum id = 0 := by decide

-- Pair (a,b) represents a+b*t in F5[t]/(t^2-3).
def mul (x y : Nat × Nat) : Nat × Nat :=
  ((x.1*y.1 + 3*x.2*y.2) % 5, (x.1*y.2 + x.2*y.1) % 5)

def extendedCubic (a b : Nat) : Nat × Nat :=
  let z := (a,b)
  let sq := mul z z
  mul z ((sq.1 + 2) % 5, sq.2)

theorem three_extension_roots : ∀ a b : Fin 5, extendedCubic a b = (0,0) ↔
    a.val = 0 ∧ (b.val = 0 ∨ b.val = 1 ∨ b.val = 4) := by decide

theorem one_order_is_insufficient :
    13^4 % 85 = 1 ∧ 85 % 17 = 0 ∧ 4 % (17-1) ≠ 0 := by decide

-- Residual distance in integer units when rounding the first coordinate.
def residual (r q : Nat) : Nat := if 2*r < q then r else q-r

theorem nearest_and_bound (r q : Nat) (hr : r < q) :
    residual r q = min r (q-r) ∧ 2 * residual r q ≤ q := by
  unfold residual
  split <;> omega

theorem midpoint_attains (s : Nat) : 2 * residual s (2*s) = 2*s := by
  unfold residual
  split <;> omega

theorem no_symmetric_odd_grid (k a b : Nat) (hs : a+b = 2*k+1) : a ≠ b := by omega

-- Row payoffs (1,0), one column. First row has probability p/q.
def choosesFirst (p q : Nat) : Bool := decide (q ≤ 2*p)
def withinFifth (p q : Nat) : Prop := 5*(q-p) ≤ q

theorem rounded_report_loses_threshold :
    choosesFirst 3 4 = choosesFirst 4 5 ∧ ¬ withinFifth 3 4 ∧ withinFifth 4 5 := by
  unfold choosesFirst withinFifth
  decide

end ComputationReview.CogenticProjections

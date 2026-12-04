import Std

/-!
# Exact scalar checks for the deposited cubic intervals

For the four equal-sign components the task is to cover each chart parameter interval
by closed certified cells. The comparison class here is the deposited dyadic partition.
Cost counts cells. For each cell the arithmetic below is integer cross multiplication of
the rational scalar tests in `validate_compact_cover_report`. Matrix-to-scalar bounds
require separate proofs.
-/
namespace MUBFullBridge.CompactCover

/-- One scalar unit in the Rust fixed-point convention. -/
def scale : Nat := 100000000000000

/-- The grid coordinate `i` represents the real parameter `(i - 16384) / 16384`. -/
def grid : Nat := 16384

/-- All scalar fields use denominator `scale`, except `z2`, which uses `scale²`.
The three parameter fields use the shifted dyadic grid. The loader checks the
constant metadata (cubic, rank 16, kernel dimension 12) against each source row. -/
structure Row where
  lo : Nat
  hi : Nat
  mid : Nat
  depth : Nat
  gW : Nat
  eW : Nat
  sW : Nat
  gV : Nat
  eV : Nat
  sV : Nat
  dH : Nat
  dT : Nat
  dQ : Nat
  z : Nat
  normL : Nat
  remE : Nat
  cube : Nat
  z2 : Nat
  margin : Nat

/-- Equality to the least integer above an exact quotient, without a division. -/
def ceilIs (num den value : Nat) : Bool :=
  decide (0 < den ∧ num ≤ den * value ∧ den * value < num + den)

/-- The three inequalities used to compare the upper and lower trace bounds.
All denominators have been cleared. -/
def Row.traceCheck (r : Row) : Bool :=
  let s := scale
  let residual := r.remE * s + r.normL * r.dQ
  decide (r.dT * r.z < s^2 ∧
    r.z^3 * residual * s^2 ≤ 8*r.cube*(s^2-r.dT*r.z)^3 ∧ 8*r.cube < s)

/-- Exact scalar checks, including every grid rounding whose inputs are deposited.
The 5 and 53 rounding constants are the least integers whose squares reach
24 and 2730 respectively. Each Gram square-root floor is checked from both sides. -/
def Row.valid (r : Row) : Bool :=
  let s := scale
  let g := r.gW
  let v := r.gV
  let e := r.eW
  let f := r.eV
  let residual := r.remE * s + r.normL * r.dQ
  r.traceCheck && decide (r.lo < r.hi ∧ r.hi ≤ 2 * grid ∧ r.lo + r.hi = 2 * r.mid ∧
    r.depth ≤ 2 ∧ (r.hi - r.lo) * 2 ^ r.depth = 8 ∧
    100 * g < s ∧ 10 * e < s ∧ 0 < r.sW ∧ (r.sW + e)^2 + g*s ≤ s^2 ∧
    s^2 < (r.sW + e + 1)^2 + g*s ∧
    100 * v < s ∧ 10 * f < s ∧ 0 < r.sV ∧ (r.sV + f)^2 + v*s ≤ s^2 ∧
    s^2 < (r.sV + f + 1)^2 + v*s ∧
    ceilIs (6*e*(2*(s+g)+e)*s + 39*(s+g)^2 + 17*s^2) (s^2) r.dH ∧
    ceilIs (s^4) (r.sW^2*r.sV) r.z ∧
    ceilIs (6*(e*(2*(s+g)+e)*(s+v+f)+(s+g)^2*f)+5*s^2) (2*s^2) r.dT ∧
    ceilIs (7*f*(2*(s+v)+f)+106*s) (2*s) r.dQ ∧
    ceilIs (r.z^3*residual*s^2) (8*(s^2-r.dT*r.z)^3) r.cube ∧
    4*r.dT < s ∧ 8*residual = r.z2 ∧ 8*(r.cube + r.margin) = s ∧
    r.cube ≤ 12499406263806 ∧ 593736194 ≤ r.margin ∧ s^2 ≤ 8*r.z2)

/-- A nonempty contiguous block; both outer endpoints are included. -/
def linked (lo hi : Nat) : List Row → Bool
  | [] => false
  | r :: tail =>
    r.valid && (r.lo == lo) &&
      (match tail with
       | [] => r.hi == hi
       | _ :: _ => linked r.hi hi tail)

/-- A balanced proof tree avoids reducing a 40,922-element list in one step.
The four indices record the first and last grid coordinates, count, and observed
maximum cubic upper numerator. Joining requires literal agreement at the seam. -/
inductive Cover : Nat → Nat → Nat → Nat → Type
  | block {a b n p} (rows : List Row)
      (ok : (linked a b rows && (rows.length == n) &&
        (rows.foldl (fun m r => max m r.cube) 0 == p)) = true) : Cover a b n p
  | join {a b c n m p q} : Cover a b n p → Cover b c m q → Cover a c (n+m) (max p q)

/-- Source order, including both sides of every shared endpoint. -/
def Cover.rows {a b n p : Nat} : Cover a b n p → List Row
  | .block rows _ => rows
  | .join s t => s.rows ++ t.rows

end MUBFullBridge.CompactCover

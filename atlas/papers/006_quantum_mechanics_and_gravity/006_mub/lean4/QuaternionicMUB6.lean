import Std

/-!
Exact Gram certificate for four bases of the right quaternionic space H^6.
R represents a + b sqrt(3). H uses the ordered Hamilton coordinates 1,i,j,k.
Nonstandard columns are scaled by 2 sqrt(6), so their squared length is 24.
All tables below are checked by definitional reduction in the kernel.
-/
namespace Mub6.Quaternionic

abbrev R := Int × Int
structure H where
  re : R
  ii : R
  jj : R
  kk : R
  deriving DecidableEq, Repr

def r (a : Int) : R := (a, 0)
def plus (x y : R) : R := (x.1 + y.1, x.2 + y.2)
def neg (x : R) : R := (-x.1, -x.2)
def times (x y : R) : R :=
  (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def four (a b c d : R) : R := plus (plus a b) (plus c d)

def scalar (a : Int) : H := ⟨r a, r 0, r 0, r 0⟩
def qi : H := ⟨r 0, r 1, r 0, r 0⟩
def qj : H := ⟨r 0, r 0, r 1, r 0⟩
def add (x y : H) : H :=
  ⟨plus x.re y.re, plus x.ii y.ii, plus x.jj y.jj, plus x.kk y.kk⟩
def minus (x : H) : H := ⟨neg x.re, neg x.ii, neg x.jj, neg x.kk⟩
def conj (x : H) : H := ⟨x.re, neg x.ii, neg x.jj, neg x.kk⟩
def mul (x y : H) : H :=
  ⟨four (times x.re y.re) (neg (times x.ii y.ii)) (neg (times x.jj y.jj)) (neg (times x.kk y.kk)),
   four (times x.re y.ii) (times x.ii y.re) (times x.jj y.kk) (neg (times x.kk y.jj)),
   four (times x.re y.jj) (neg (times x.ii y.kk)) (times x.jj y.re) (times x.kk y.ii),
   four (times x.re y.kk) (times x.ii y.jj) (neg (times x.jj y.ii)) (times x.kk y.re)⟩
def normSq (x : H) : R :=
  four (times x.re x.re) (times x.ii x.ii) (times x.jj x.jj) (times x.kk x.kk)

/-- Twice the complex phase omega^n, with omega = (-1+i sqrt(3))/2. -/
def twicePhase (n : Nat) : H :=
  match n % 3 with
  | 0 => scalar 2
  | 1 => ⟨r (-1), (0, 1), r 0, r 0⟩
  | _ => ⟨r (-1), (0, -1), r 0, r 0⟩

abbrev BasisId := Fin 4
abbrev Index := Fin 6
abbrev Family := BasisId → Index → Index → H

/-- Row and column are (qutrit, qubit) in lexicographic order. The complex
phase multiplies the quaternion on the left. The parameter exposes a control. -/
def entryWith (lastAxis : H) (b : BasisId) (c row : Index) : H :=
  if b.val = 0 then
    if row = c then scalar 1 else scalar 0
  else
    let x := row.val / 2
    let phase := twicePhase (x * (c.val / 2) + (b.val - 1) * x * x)
    let axis := if row.val % 2 = 0 || b.val = 1 then scalar 1
                else if b.val = 2 then qi else lastAxis
    let signed := if row.val % 2 = 1 && c.val % 2 = 1 then minus axis else axis
    mul phase signed

def entries : Family := entryWith qj
def lengthSq (b : BasisId) : Int := if b.val = 0 then 1 else 24

/-- Right-Hilbert-space inner product, conjugate-linear in its first argument. -/
def gram (columns : Family) (b : BasisId) (c : Index) (d : BasisId) (e : Index) : H :=
  (List.finRange 6).foldl (fun acc row =>
    add acc (mul (conj (columns b c row)) (columns d e row))) (scalar 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem within_basis_gram (b : BasisId) (c e : Index) :
    gram entries b c b e = (if c = e then scalar (lengthSq b) else scalar 0) := by
  revert b c e
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem between_basis_norm (b d : BasisId) (c e : Index) (h : b.val < d.val) :
    times (r 6) (normSq (gram entries b c d e)) = r (lengthSq b * lengthSq d) := by
  revert b d c e
  decide

theorem positive_lengths (b : BasisId) : 0 < lengthSq b := by
  revert b
  decide

/-- Replacing j with 1 repeats the qubit axis. With these two columns the
norm-square is 192 instead of the required 96. -/
theorem repeated_axis_control :
    normSq (gram (entryWith (scalar 1)) 1 0 3 0) = r 192 ∧
    times (r 6) (r 192) ≠ r (lengthSq 1 * lengthSq 3) := by decide

#print axioms within_basis_gram
#print axioms between_basis_norm
#print axioms positive_lengths
#print axioms repeated_axis_control

end Mub6.Quaternionic

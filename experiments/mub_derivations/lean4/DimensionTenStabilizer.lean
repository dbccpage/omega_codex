import Std

/-!
Exact core-only Lean 4.33.0 algebraic mechanization of the `d = 10` antiunitary
Clifford stabilizer `(cl2_index = 17, cl5_index = 2966)` for the canonical
3-MUB product triple `{Z_2 tensor Z_5, X_2 tensor Q_0, Y_2 tensor Q_1}` over
`Z[i, omega_5] = Z[zeta_20]`.

Proves without Mathlib, `sorry`, `native_decide`, or custom declarations:
1. Exact cyclotomic rings `Z5 = Z[omega_5]` (including the real Gauss sum
   `g_5^2 = 5`) and `Z20 = Z[i, omega_5]`.
2. Tensor-factored construction of `U = Q_17 tensor V_2966 = (1/sqrt(10)) * uMat`
   satisfying `uMat^T = uMat`, `uMat * conj(uMat) = 10 I_10`, `uMat^* uMat = 10 I_10`,
   `trace(uMat) = 0`, so antiunitary `K(w) = U * conj(w)` is a non-scalar exact
   involution (`K^2 = +I_10`, group order `2`).
3. Exact preservation of all 30 vectors of the canonical `d = 10` 3-MUB triple
   via an explicit involution `pi30 : Fin 30 → Fin 30` (2 fixed points, 14 two-cycles)
   and exact `pi30`-invariance of the feasibility wall functional
   `feasibilityWall30 (fun k => p (pi30 k)) = feasibilityWall30 p`.
4. General algebraic `2d`-dimensional identity over `Rat` (with exact concrete `d = 10`
   operator identities over `Z20`): any symmetric complex unitary `U = A + i B`
   induces a `2d × 2d` real involution `K_R` with `tr(K_R) = 0`, `K_R J = -J K_R`,
   `J^2 = -I`, complementary orthogonal projectors `P_+, P_-` of trace `d`, and
   two-sided `J`-bijection `Fix(K_R) <-> AntiFix(K_R)` via `J` and `negJ`
   (giving real fixed-locus dimension `10` of `20` at `d = 10`).
5. Unitary-only negative controls proving `w ↦ U w` (without conjugation) destroys
   the canonical triple (max normalized squared overlap `1/5` on `U (B_2)_0`) and
   has projective order `4 != 2`, plus typed `D10CliffordCensusTerms` refuting the
   earlier trivial-stabilizer claim while keeping `globalOptimumStatus = "OPEN"`.

AuthorityEffect: None.
-/
namespace MUB.DimensionTenStabilizer

-- ============================================================================
-- Section 1: Exact Cyclotomic Rings Z5 = Z[omega_5] and Z20 = Z[i, omega_5]
-- ============================================================================

/-- Exact element `a0 + a1*w + a2*w^2 + a3*w^3` of `Z[omega_5]`
where `w^4 = -1 - w - w^2 - w^3` and `w^5 = 1`. -/
structure Z5 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq, Repr

namespace Z5

def zero : Z5 := ⟨0, 0, 0, 0⟩
def one : Z5 := ⟨1, 0, 0, 0⟩
def ofInt (n : Int) : Z5 := ⟨n, 0, 0, 0⟩

def add (x y : Z5) : Z5 :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩

def sub (x y : Z5) : Z5 :=
  ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3⟩

def neg (x : Z5) : Z5 :=
  ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩

def mul (x y : Z5) : Z5 :=
  let p0 := x.a0 * y.a0
  let p1 := x.a0 * y.a1 + x.a1 * y.a0
  let p2 := x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0
  let p3 := x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0
  let p4 := x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1
  let p5 := x.a2 * y.a3 + x.a3 * y.a2
  let p6 := x.a3 * y.a3
  ⟨p0 + p5 - p4, p1 + p6 - p4, p2 - p4, p3 - p4⟩

/-- Conjugation `conj(w^k) = w^(5 - k)` using `w^4 = -1 - w - w^2 - w^3`. -/
def conj (x : Z5) : Z5 :=
  ⟨x.a0 - x.a1, -x.a1, x.a3 - x.a1, x.a2 - x.a1⟩

def absSq (x : Z5) : Z5 :=
  mul (conj x) x

def w5Pow (k : Nat) : Z5 :=
  match k % 5 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1⟩

/-- Exact real quadratic Gauss sum `g_5 = 1 + 2*w + 2*w^4 = -1 - 2*w^2 - 2*w^3` in `Z[omega_5]`. -/
def gauss5 : Z5 := ⟨-1, 0, -2, -2⟩

theorem gauss5_real : conj gauss5 = gauss5 := by decide

theorem gauss5_sq : mul gauss5 gauss5 = ofInt 5 := by decide

theorem add_comm (x y : Z5) : add x y = add y x := by
  cases x; cases y; simp only [add, Z5.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem add_assoc (x y z : Z5) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add, Z5.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem add_zero (x : Z5) : add x zero = x := by
  cases x; simp [add, zero]

theorem zero_add (x : Z5) : add zero x = x := by
  cases x; simp [add, zero]

theorem mul_comm (x y : Z5) : mul x y = mul y x := by
  cases x; cases y; simp only [mul, Z5.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem mul_assoc (x y z : Z5) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z; simp only [mul, Z5.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem left_distrib (x y z : Z5) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z; simp only [mul, add, Z5.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem right_distrib (x y z : Z5) : mul (add x y) z = add (mul x z) (mul y z) := by
  cases x; cases y; cases z; simp only [mul, add, Z5.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem mul_one (x : Z5) : mul x one = x := by
  cases x; simp [mul, one]

theorem one_mul (x : Z5) : mul one x = x := by
  cases x; simp [mul, one]

theorem mul_zero (x : Z5) : mul x zero = zero := by
  cases x; simp [mul, zero]

theorem zero_mul (x : Z5) : mul zero x = zero := by
  cases x; simp [mul, zero]

theorem conj_add (x y : Z5) : conj (add x y) = add (conj x) (conj y) := by
  cases x; cases y; simp only [conj, add, Z5.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem conj_mul (x y : Z5) : conj (mul x y) = mul (conj x) (conj y) := by
  cases x; cases y; simp only [conj, mul, Z5.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem conj_conj (x : Z5) : conj (conj x) = x := by
  cases x; simp only [conj, Z5.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem neg_add_dist (x y : Z5) : neg (add x y) = add (neg x) (neg y) := by
  cases x; cases y; simp only [neg, add, Z5.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem sub_add_dist (a b c d : Z5) :
    sub (add a b) (add c d) = add (sub a c) (sub b d) := by
  cases a; cases b; cases c; cases d; simp only [sub, add, Z5.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

end Z5

/-- Exact element `re + i * im` of `Z[i, omega_5] = Z[zeta_20]`. -/
structure Z20 where
  re : Z5
  im : Z5
  deriving DecidableEq, Repr

namespace Z20

def zero : Z20 := ⟨Z5.zero, Z5.zero⟩
def one : Z20 := ⟨Z5.one, Z5.zero⟩
def iUnit : Z20 := ⟨Z5.zero, Z5.one⟩
def ofZ5 (r : Z5) : Z20 := ⟨r, Z5.zero⟩
def ofInt (n : Int) : Z20 := ofZ5 (Z5.ofInt n)

def add (x y : Z20) : Z20 :=
  ⟨Z5.add x.re y.re, Z5.add x.im y.im⟩

def neg (x : Z20) : Z20 :=
  ⟨Z5.neg x.re, Z5.neg x.im⟩

def mul (x y : Z20) : Z20 :=
  ⟨Z5.sub (Z5.mul x.re y.re) (Z5.mul x.im y.im),
   Z5.add (Z5.mul x.re y.im) (Z5.mul x.im y.re)⟩

def conj (x : Z20) : Z20 :=
  ⟨Z5.conj x.re, Z5.neg (Z5.conj x.im)⟩

def absSq (x : Z20) : Z20 :=
  mul (conj x) x

theorem add_comm (x y : Z20) : add x y = add y x := by
  cases x; cases y; simp [add, Z5.add_comm]

theorem add_assoc (x y z : Z20) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp [add, Z5.add_assoc]

theorem add_zero (x : Z20) : add x zero = x := by
  cases x; simp [add, zero, Z5.add_zero]

theorem zero_add (x : Z20) : add zero x = x := by
  cases x; simp [add, zero, Z5.zero_add]

theorem mul_comm (x y : Z20) : mul x y = mul y x := by
  rcases x with ⟨⟨x0, x1, x2, x3⟩, ⟨u0, u1, u2, u3⟩⟩
  rcases y with ⟨⟨y0, y1, y2, y3⟩, ⟨v0, v1, v2, v3⟩⟩
  simp only [mul, Z5.mul, Z5.add, Z5.sub, Z20.mk.injEq, Z5.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem mul_assoc (x y z : Z20) : mul (mul x y) z = mul x (mul y z) := by
  rcases x with ⟨⟨x0, x1, x2, x3⟩, ⟨u0, u1, u2, u3⟩⟩
  rcases y with ⟨⟨y0, y1, y2, y3⟩, ⟨v0, v1, v2, v3⟩⟩
  rcases z with ⟨⟨z0, z1, z2, z3⟩, ⟨w0, w1, w2, w3⟩⟩
  simp only [mul, Z5.mul, Z5.add, Z5.sub, Z20.mk.injEq, Z5.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem left_distrib (x y z : Z20) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z
  simp only [mul, add, Z20.mk.injEq, Z5.left_distrib]
  constructor
  · exact Z5.sub_add_dist _ _ _ _
  · simp only [Z5.add_assoc]
    congr 1
    rw [← Z5.add_assoc, Z5.add_comm (Z5.mul _ _) (Z5.mul _ _), Z5.add_assoc]

theorem right_distrib (x y z : Z20) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_one (x : Z20) : mul x one = x := by
  rcases x with ⟨⟨r0, r1, r2, r3⟩, ⟨i0, i1, i2, i3⟩⟩
  simp only [mul, one, Z5.one, Z5.zero, Z5.mul, Z5.add, Z5.sub, Z20.mk.injEq, Z5.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem one_mul (x : Z20) : mul one x = x := by
  rw [mul_comm, mul_one]

theorem mul_zero (x : Z20) : mul x zero = zero := by
  rcases x with ⟨⟨r0, r1, r2, r3⟩, ⟨i0, i1, i2, i3⟩⟩
  simp only [mul, zero, Z5.zero, Z5.mul, Z5.add, Z5.sub, Z20.mk.injEq, Z5.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem zero_mul (x : Z20) : mul zero x = zero := by
  rw [mul_comm, mul_zero]

theorem conj_add (x y : Z20) : conj (add x y) = add (conj x) (conj y) := by
  cases x; cases y; simp [conj, add, Z5.conj_add, Z5.neg_add_dist]

theorem conj_mul (x y : Z20) : conj (mul x y) = mul (conj x) (conj y) := by
  rcases x with ⟨⟨x0, x1, x2, x3⟩, ⟨u0, u1, u2, u3⟩⟩
  rcases y with ⟨⟨y0, y1, y2, y3⟩, ⟨v0, v1, v2, v3⟩⟩
  simp only [conj, mul, Z5.conj, Z5.mul, Z5.add, Z5.sub, Z5.neg, Z20.mk.injEq, Z5.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem conj_conj (x : Z20) : conj (conj x) = x := by
  rcases x with ⟨⟨r0, r1, r2, r3⟩, ⟨i0, i1, i2, i3⟩⟩
  simp only [conj, Z5.conj, Z5.neg, Z20.mk.injEq, Z5.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem ofZ5_add (x y : Z5) : ofZ5 (Z5.add x y) = add (ofZ5 x) (ofZ5 y) := by
  simp [ofZ5, add, Z5.add_zero]

theorem ofZ5_mul (x y : Z5) : ofZ5 (Z5.mul x y) = mul (ofZ5 x) (ofZ5 y) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  simp only [ofZ5, mul, Z5.zero, Z5.mul, Z5.add, Z5.sub, Z20.mk.injEq, Z5.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem conj_ofZ5 (x : Z5) : conj (ofZ5 x) = ofZ5 (Z5.conj x) := by
  simp [conj, ofZ5, Z5.conj, Z5.neg, Z5.zero]

theorem absSq_mul (x y : Z20) : absSq (mul x y) = mul (absSq x) (absSq y) := by
  simp only [absSq, conj_mul]
  calc
    mul (mul (conj x) (conj y)) (mul x y)
        = mul (conj x) (mul (conj y) (mul x y)) := mul_assoc _ _ _
    _ = mul (conj x) (mul (mul (conj y) x) y) := by rw [← mul_assoc (conj y) x y]
    _ = mul (conj x) (mul (mul x (conj y)) y) := by rw [mul_comm (conj y) x]
    _ = mul (conj x) (mul x (mul (conj y) y)) := by rw [mul_assoc x (conj y) y]
    _ = mul (mul (conj x) x) (mul (conj y) y) := by rw [← mul_assoc (conj x) x (mul (conj y) y)]

end Z20

-- ============================================================================
-- Section 2: Factor Operators Q_17 (2x2), V_2966 (5x5) & Tensor U = Q tensor V
-- ============================================================================

def sum2 (f : Fin 2 → Z20) : Z20 :=
  Z20.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)

def sum5Z5 (f : Fin 5 → Z5) : Z5 :=
  Z5.add (Z5.add (Z5.add (Z5.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
    (f ⟨2, by decide⟩)) (f ⟨3, by decide⟩)) (f ⟨4, by decide⟩)

def sum5 (f : Fin 5 → Z20) : Z20 :=
  Z20.add (Z20.add (Z20.add (Z20.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
    (f ⟨2, by decide⟩)) (f ⟨3, by decide⟩)) (f ⟨4, by decide⟩)

/-- Canonical `10`-term sum ordered by `(q, r) ↦ 5*q + r` (matches `Fin 10` linearly). -/
def sum10 (f : Fin 10 → Z20) : Z20 :=
  sum2 fun q => sum5 fun r => f ⟨5 * q.val + r.val, by omega⟩

theorem sum2_add (f g : Fin 2 → Z20) :
    sum2 (fun q => Z20.add (f q) (g q)) = Z20.add (sum2 f) (sum2 g) := by
  simp only [sum2, Z20.add_assoc]
  congr 1
  rw [← Z20.add_assoc, Z20.add_comm (g _) (f _), Z20.add_assoc]

theorem sum5_add (f g : Fin 5 → Z20) :
    sum5 (fun r => Z20.add (f r) (g r)) = Z20.add (sum5 f) (sum5 g) := by
  simp only [sum5, Z20.add, Z5.add, Z20.mk.injEq, Z5.mk.injEq]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

theorem sum2_mul_left (c : Z20) (f : Fin 2 → Z20) :
    sum2 (fun q => Z20.mul c (f q)) = Z20.mul c (sum2 f) := by
  simp [sum2, Z20.left_distrib]

theorem sum5_mul_left (c : Z20) (f : Fin 5 → Z20) :
    sum5 (fun r => Z20.mul c (f r)) = Z20.mul c (sum5 f) := by
  simp [sum5, Z20.left_distrib]

theorem sum5_ofZ5 (f : Fin 5 → Z5) :
    sum5 (fun r => Z20.ofZ5 (f r)) = Z20.ofZ5 (sum5Z5 f) := by
  simp [sum5, sum5Z5, Z20.ofZ5_add]

theorem sum10_kron (a : Fin 2 → Z20) (b : Fin 5 → Z20) :
    sum10 (fun k => Z20.mul (a ⟨k.val / 5, by omega⟩) (b ⟨k.val % 5, by omega⟩)) =
      Z20.mul (sum2 a) (sum5 b) := by
  unfold sum10
  have hinner : ∀ q : Fin 2,
      (sum5 fun r : Fin 5 => Z20.mul (a ⟨(5 * q.val + r.val) / 5, by omega⟩)
          (b ⟨(5 * q.val + r.val) % 5, by omega⟩)) =
        Z20.mul (a q) (sum5 b) := by
    intro q
    have hstep : (fun r : Fin 5 => Z20.mul (a ⟨(5 * q.val + r.val) / 5, by omega⟩)
          (b ⟨(5 * q.val + r.val) % 5, by omega⟩)) =
        (fun r : Fin 5 => Z20.mul (a q) (b r)) := by
      funext r
      have hd : (⟨(5 * q.val + r.val) / 5, by omega⟩ : Fin 2) = q :=
        Fin.ext (by dsimp only; omega)
      have hm : (⟨(5 * q.val + r.val) % 5, by omega⟩ : Fin 5) = r :=
        Fin.ext (by dsimp only; omega)
      rw [hd, hm]
    rw [hstep, sum5_mul_left]
  change sum2 (fun q => sum5 fun r => Z20.mul (a ⟨(5 * q.val + r.val) / 5, by omega⟩)
      (b ⟨(5 * q.val + r.val) % 5, by omega⟩)) = Z20.mul (sum2 a) (sum5 b)
  simp only [sum2]
  rw [hinner ⟨0, by decide⟩, hinner ⟨1, by decide⟩, Z20.right_distrib]

private theorem finRange10_eq :
    List.finRange 10 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩] := by
  decide

theorem sum10_eq_list_foldl (f : Fin 10 → Z20) :
    sum10 f = (List.finRange 10).foldl (fun acc i => Z20.add acc (f i)) Z20.zero := by
  rw [finRange10_eq]
  simp only [sum10, sum2, sum5, List.foldl, Z20.zero_add, Z20.add_assoc]

/-- Qubit factor `tilde_Q = sqrt(2) * (H X Z) = [[1, -1], [-1, -1]]` (`cl2_index = 17`). -/
def qMat (i j : Fin 2) : Z20 :=
  match i.val, j.val with
  | 0, 0 => Z20.one
  | _, _ => Z20.neg Z20.one

/-- Quint factor `tilde_V = sqrt(5) * V_2966` (`cl5_index = 2966`):
`tilde_V[j, k] = -omega_5^((2 + 2*(j - 1)*(k - 1)) mod 5)`. -/
def vMat (j k : Fin 5) : Z5 :=
  Z5.neg (Z5.w5Pow ((2 + 2 * ((j.val + 4) % 5) * ((k.val + 4) % 5)) % 5))

/-- Full `10x10` scaled Clifford operator `tilde_U = tilde_Q tensor tilde_V = sqrt(10) * U`. -/
def uMat (i j : Fin 10) : Z20 :=
  Z20.mul (qMat ⟨i.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩)
    (Z20.ofZ5 (vMat ⟨i.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩))

def matMul2 (A B : Fin 2 → Fin 2 → Z20) (i j : Fin 2) : Z20 :=
  sum2 fun k => Z20.mul (A i k) (B k j)

def matMul5Z5 (A B : Fin 5 → Fin 5 → Z5) (i j : Fin 5) : Z5 :=
  sum5Z5 fun k => Z5.mul (A i k) (B k j)

def matMul10 (A B : Fin 10 → Fin 10 → Z20) (i j : Fin 10) : Z20 :=
  sum10 fun k => Z20.mul (A i k) (B k j)

def matConj10 (A : Fin 10 → Fin 10 → Z20) (i j : Fin 10) : Z20 :=
  Z20.conj (A i j)

def matAdj10 (A : Fin 10 → Fin 10 → Z20) (i j : Fin 10) : Z20 :=
  Z20.conj (A j i)

def trace10 (A : Fin 10 → Fin 10 → Z20) : Z20 :=
  sum10 fun i => A i i

/-- Scaled antiunitary action `K_tilde(w) = tilde_U * conj(w) = sqrt(10) * K(w)`. -/
def kAction (w : Fin 10 → Z20) (i : Fin 10) : Z20 :=
  sum10 fun j => Z20.mul (uMat i j) (Z20.conj (w j))

/-- Scaled unitary action `U_tilde(w) = tilde_U * w` (dropping conjugation — negative control). -/
def uAction (w : Fin 10 → Z20) (i : Fin 10) : Z20 :=
  sum10 fun j => Z20.mul (uMat i j) (w j)

theorem qMat_symm : ∀ i j : Fin 2, qMat i j = qMat j i := by decide

theorem qMat_antiunitary_involution :
    ∀ i j : Fin 2, matMul2 qMat (fun r c => Z20.conj (qMat r c)) i j =
      if i = j then Z20.ofInt 2 else Z20.zero := by
  decide

theorem qMat_trace_zero : sum2 (fun i => qMat i i) = Z20.zero := by decide

theorem vMat_symm : ∀ i j : Fin 5, vMat i j = vMat j i := by decide

theorem vMat_antiunitary_involution :
    ∀ i j : Fin 5, matMul5Z5 vMat (fun r c => Z5.conj (vMat r c)) i j =
      if i = j then Z5.ofInt 5 else Z5.zero := by
  decide

/-- Unitary `V^2` is NOT scalar (`V^2[0, 2] = 5 * w5^4 != 0` and `V^2[0, 0] = 0`),
while `V^4 = 25 * w5^3 * I_5` (projective unitary order `4`, not `2`). -/
theorem vMat_unitary_order_four_not_two :
    let v2 := matMul5Z5 vMat vMat
    let v4 := matMul5Z5 v2 v2
    v2 ⟨0, by decide⟩ ⟨2, by decide⟩ = Z5.mul (Z5.ofInt 5) (Z5.w5Pow 4) ∧
    v2 ⟨0, by decide⟩ ⟨2, by decide⟩ ≠ Z5.zero ∧
    v2 ⟨0, by decide⟩ ⟨0, by decide⟩ = Z5.zero ∧
    ∀ i j : Fin 5, v4 i j = if i = j then Z5.mul (Z5.ofInt 25) (Z5.w5Pow 3) else Z5.zero := by
  decide

theorem uMat_symm (i j : Fin 10) : uMat i j = uMat j i := by
  simp only [uMat, qMat_symm, vMat_symm]

/-- Full `10x10` antiunitary involution identity: `tilde_U * conj(tilde_U) = 10 * I_10`,
equivalently `K^2 = +I_10` for `K = (1/sqrt(10)) * tilde_U ∘ conj`. -/
theorem uMat_antiunitary_involution (i j : Fin 10) :
    matMul10 uMat (matConj10 uMat) i j = if i = j then Z20.ofInt 10 else Z20.zero := by
  unfold matMul10 matConj10 uMat
  have hfun : (fun k : Fin 10 =>
      Z20.mul
        (Z20.mul (qMat ⟨i.val / 5, by omega⟩ ⟨k.val / 5, by omega⟩)
          (Z20.ofZ5 (vMat ⟨i.val % 5, by omega⟩ ⟨k.val % 5, by omega⟩)))
        (Z20.conj (Z20.mul (qMat ⟨k.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩)
          (Z20.ofZ5 (vMat ⟨k.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩))))) =
      (fun k : Fin 10 =>
        Z20.mul
          (Z20.mul (qMat ⟨i.val / 5, by omega⟩ ⟨k.val / 5, by omega⟩)
            (Z20.conj (qMat ⟨k.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩)))
          (Z20.ofZ5 (Z5.mul (vMat ⟨i.val % 5, by omega⟩ ⟨k.val % 5, by omega⟩)
            (Z5.conj (vMat ⟨k.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩))))) := by
    funext k
    rw [Z20.conj_mul, Z20.conj_ofZ5, Z20.ofZ5_mul]
    rw [Z20.mul_assoc, ← Z20.mul_assoc (Z20.ofZ5 _) (Z20.conj _) (Z20.ofZ5 _)]
    rw [Z20.mul_comm (Z20.ofZ5 _) (Z20.conj _), Z20.mul_assoc, ← Z20.mul_assoc]
  rw [hfun]
  rw [sum10_kron
    (fun q => Z20.mul (qMat ⟨i.val / 5, by omega⟩ q) (Z20.conj (qMat q ⟨j.val / 5, by omega⟩)))
    (fun r => Z20.ofZ5 (Z5.mul (vMat ⟨i.val % 5, by omega⟩ r) (Z5.conj (vMat r ⟨j.val % 5, by omega⟩))))]
  rw [sum5_ofZ5]
  change Z20.mul (matMul2 qMat (fun r c => Z20.conj (qMat r c)) ⟨i.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩)
    (Z20.ofZ5 (matMul5Z5 vMat (fun r c => Z5.conj (vMat r c)) ⟨i.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩)) = _
  rw [qMat_antiunitary_involution, vMat_antiunitary_involution]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    decide
  · have hneq : (⟨i.val / 5, by omega⟩ : Fin 2) ≠ ⟨j.val / 5, by omega⟩ ∨
        (⟨i.val % 5, by omega⟩ : Fin 5) ≠ ⟨j.val % 5, by omega⟩ := by
      by_cases hq : i.val / 5 = j.val / 5
      · right; intro hm
        apply hij
        apply Fin.ext
        have hm' : i.val % 5 = j.val % 5 := congrArg Fin.val hm
        omega
      · left; intro hq'
        exact hq (congrArg Fin.val hq')
    simp only [hij, ↓reduceIte]
    rcases hneq with hq | hr
    · simp only [hq, ↓reduceIte, Z20.zero_mul]
    · simp only [hr, ↓reduceIte]
      change Z20.mul _ Z20.zero = Z20.zero
      exact Z20.mul_zero _

/-- Full `10x10` unitarity `tilde_U^* tilde_U = 10 * I_10` (follows from symmetry + involution). -/
theorem uMat_unitary (i j : Fin 10) :
    matMul10 (matAdj10 uMat) uMat i j = if i = j then Z20.ofInt 10 else Z20.zero := by
  have h1 : matMul10 (matAdj10 uMat) uMat i j = Z20.conj (matMul10 uMat (matConj10 uMat) i j) := by
    unfold matMul10 matAdj10 matConj10
    have hconj_sum : ∀ f : Fin 10 → Z20, Z20.conj (sum10 f) = sum10 (fun k => Z20.conj (f k)) := by
      intro f; simp [sum10, sum2, sum5, Z20.conj_add]
    rw [hconj_sum]
    congr 1
    funext k
    rw [Z20.conj_mul, Z20.conj_conj, uMat_symm k i]
  rw [h1, uMat_antiunitary_involution i j]
  split <;> decide

theorem uMat_trace_zero : trace10 uMat = Z20.zero := by
  unfold trace10 uMat
  rw [sum10_kron (fun q => qMat q q) (fun r => Z20.ofZ5 (vMat r r))]
  rw [qMat_trace_zero, Z20.zero_mul]

/-- Universal exact involution on EVERY vector `w : Fin 10 → Z20`:
`K_tilde (K_tilde w) = 10 * w`, i.e., normalized `K^2(w) = +w`. -/
theorem kAction_involutive (w : Fin 10 → Z20) (i : Fin 10) :
    kAction (kAction w) i = Z20.mul (Z20.ofInt 10) (w i) := by
  unfold kAction
  have hconj_sum : ∀ f : Fin 10 → Z20, Z20.conj (sum10 f) = sum10 (fun k => Z20.conj (f k)) := by
    intro f; simp [sum10, sum2, sum5, Z20.conj_add]
  have hmul_sum : ∀ c : Z20, ∀ f : Fin 10 → Z20,
      Z20.mul c (sum10 f) = sum10 (fun k => Z20.mul c (f k)) := by
    intro c f; simp [sum10, sum2, sum5, Z20.left_distrib]
  have hswap : ∀ F : Fin 10 → Fin 10 → Z20,
      sum10 (fun j => sum10 (fun l => F j l)) = sum10 (fun l => sum10 (fun j => F j l)) := by
    intro F
    simp only [sum10]
    have h25 : ∀ G : Fin 2 → Fin 5 → Z20,
        sum2 (fun q => sum5 (fun r => G q r)) = sum5 (fun r => sum2 (fun q => G q r)) := by
      intro G; simp only [sum2, sum5, Z20.add, Z5.add, Z20.mk.injEq, Z5.mk.injEq]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
    have h55 : ∀ G : Fin 5 → Fin 5 → Z20,
        sum5 (fun a => sum5 (fun b => G a b)) = sum5 (fun b => sum5 (fun a => G a b)) := by
      intro G; simp only [sum5, Z20.add, Z5.add, Z20.mk.injEq, Z5.mk.injEq]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
    have h22 : ∀ G : Fin 2 → Fin 2 → Z20,
        sum2 (fun a => sum2 (fun b => G a b)) = sum2 (fun b => sum2 (fun a => G a b)) := by
      intro G; simp only [sum2, Z20.add, Z5.add, Z20.mk.injEq, Z5.mk.injEq]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
    calc
      sum2 (fun q => sum5 (fun r => sum2 (fun q' => sum5 (fun r' =>
          F ⟨5 * q.val + r.val, by omega⟩ ⟨5 * q'.val + r'.val, by omega⟩))))
          = sum2 (fun q => sum2 (fun q' => sum5 (fun r => sum5 (fun r' =>
              F ⟨5 * q.val + r.val, by omega⟩ ⟨5 * q'.val + r'.val, by omega⟩)))) := by
            congr 1; funext q; exact (h25 _).symm
      _ = sum2 (fun q' => sum2 (fun q => sum5 (fun r => sum5 (fun r' =>
            F ⟨5 * q.val + r.val, by omega⟩ ⟨5 * q'.val + r'.val, by omega⟩)))) := h22 _
      _ = sum2 (fun q' => sum2 (fun q => sum5 (fun r' => sum5 (fun r =>
            F ⟨5 * q.val + r.val, by omega⟩ ⟨5 * q'.val + r'.val, by omega⟩)))) := by
            congr 1; funext q'; congr 1; funext q; exact h55 _
      _ = sum2 (fun q' => sum5 (fun r' => sum2 (fun q => sum5 (fun r =>
            F ⟨5 * q.val + r.val, by omega⟩ ⟨5 * q'.val + r'.val, by omega⟩)))) := by
            congr 1; funext q'; exact h25 _
  have h1 : (sum10 fun j => Z20.mul (uMat i j) (Z20.conj (sum10 fun l => Z20.mul (uMat j l) (Z20.conj (w l))))) =
      sum10 (fun l => Z20.mul (matMul10 uMat (matConj10 uMat) i l) (w l)) := by
    have hstep1 : (fun j => Z20.mul (uMat i j) (Z20.conj (sum10 fun l => Z20.mul (uMat j l) (Z20.conj (w l))))) =
        (fun j => sum10 fun l => Z20.mul (Z20.mul (uMat i j) (Z20.conj (uMat j l))) (w l)) := by
      funext j
      rw [hconj_sum, hmul_sum]
      congr 1; funext l
      rw [Z20.conj_mul, Z20.conj_conj, Z20.mul_assoc]
    rw [hstep1, hswap]
    congr 1; funext l
    unfold matMul10 matConj10
    have hrmul : ∀ f : Fin 10 → Z20, ∀ c : Z20,
        sum10 (fun j => Z20.mul (f j) c) = Z20.mul (sum10 f) c := by
      intro f c
      calc
        sum10 (fun j => Z20.mul (f j) c) = sum10 (fun j => Z20.mul c (f j)) := by
          congr 1; funext j; exact Z20.mul_comm _ _
        _ = Z20.mul c (sum10 f) := (hmul_sum c f).symm
        _ = Z20.mul (sum10 f) c := Z20.mul_comm _ _
    exact hrmul (fun j => Z20.mul (uMat i j) (Z20.conj (uMat j l))) (w l)
  rw [h1]
  have hdelta : ∀ (x : Fin 10) (g : Fin 10 → Z20),
      sum10 (fun l => if x = l then g l else Z20.zero) = g x := by
    intro x g
    rcases x with ⟨xn, hxn⟩
    match xn with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [sum10, sum2, sum5, Z20.add_zero, Z20.zero_add]
    | n + 10 => omega
  have hsimp : (fun l => Z20.mul (matMul10 uMat (matConj10 uMat) i l) (w l)) =
      (fun l => if i = l then Z20.mul (Z20.ofInt 10) (w l) else Z20.zero) := by
    funext l
    rw [uMat_antiunitary_involution i l]
    split
    · rfl
    · exact Z20.zero_mul _
  rw [hsimp, hdelta i (fun l => Z20.mul (Z20.ofInt 10) (w l))]

def e0Vec10 : Fin 10 → Z20 := fun i => if i.val = 0 then Z20.one else Z20.zero

/-- `K` is strictly non-scalar (hence has exact group order `2`, generating `Z/2 = {I, K}`):
`K_tilde(e_0)[5] != 0` while `e_0[5] = 0`. -/
theorem kAction_nonscalar_order_two :
    ∀ c : Z20, kAction e0Vec10 ≠ fun i => Z20.mul c (e0Vec10 i) := by
  intro c h
  have h5 := congrFun h ⟨5, by decide⟩
  have h5_rhs : Z20.mul c (e0Vec10 ⟨5, by decide⟩) = Z20.zero := by
    simp [e0Vec10, Z20.mul_zero]
  rw [h5_rhs] at h5
  have hne : kAction e0Vec10 ⟨5, by decide⟩ ≠ Z20.zero := by decide
  exact hne h5

-- ============================================================================
-- Section 3: Canonical d = 10 3-MUB Triple & Exact Preservation Under K
-- ============================================================================

/-- Qubit factor bases `Z_2, X_2, Y_2` (squared column norms `1, 2, 2`). -/
def qBasis (b : Fin 3) (c r : Fin 2) : Z20 :=
  match b.val, c.val, r.val with
  | 0, 0, 0 => Z20.one
  | 0, 1, 1 => Z20.one
  | 0, _, _ => Z20.zero
  | 1, 1, 1 => Z20.neg Z20.one
  | 1, _, _ => Z20.one
  | _, 0, 0 => Z20.one
  | _, 0, 1 => Z20.iUnit
  | _, 1, 0 => Z20.one
  | _, _, _ => Z20.neg Z20.iUnit

def qNormSq (b : Fin 3) : Int :=
  match b.val with
  | 0 => 1
  | _ => 2

/-- Quint factor bases `Z_5, Q_0 = F_5, Q_1` (squared column norms `1, 5, 5`). -/
def vBasis (b : Fin 3) (c r : Fin 5) : Z5 :=
  match b.val with
  | 0 => if c = r then Z5.one else Z5.zero
  | 1 => Z5.w5Pow (r.val * c.val)
  | _ => Z5.w5Pow (r.val * r.val + r.val * c.val)

def vNormSq (b : Fin 3) : Int :=
  match b.val with
  | 0 => 1
  | _ => 5

/-- Canonical `d = 10` 3-MUB triple `{Z_2 tensor Z_5, X_2 tensor Q_0, Y_2 tensor Q_1}`. -/
def d10Triple (b : Fin 3) (c r : Fin 10) : Z20 :=
  Z20.mul (qBasis b ⟨c.val / 5, by omega⟩ ⟨r.val / 5, by omega⟩)
    (Z20.ofZ5 (vBasis b ⟨c.val % 5, by omega⟩ ⟨r.val % 5, by omega⟩))

def d10NormSq (b : Fin 3) : Int := qNormSq b * vNormSq b

def inner2 (u v : Fin 2 → Z20) : Z20 :=
  sum2 fun r => Z20.mul (Z20.conj (u r)) (v r)

def inner5Z5 (u v : Fin 5 → Z5) : Z5 :=
  sum5Z5 fun r => Z5.mul (Z5.conj (u r)) (v r)

def inner10 (u v : Fin 10 → Z20) : Z20 :=
  sum10 fun r => Z20.mul (Z20.conj (u r)) (v r)

theorem inner10_kron (u1 v1 : Fin 2 → Z20) (u2 v2 : Fin 5 → Z5) :
    inner10 (fun r => Z20.mul (u1 ⟨r.val / 5, by omega⟩) (Z20.ofZ5 (u2 ⟨r.val % 5, by omega⟩)))
            (fun r => Z20.mul (v1 ⟨r.val / 5, by omega⟩) (Z20.ofZ5 (v2 ⟨r.val % 5, by omega⟩))) =
      Z20.mul (inner2 u1 v1) (Z20.ofZ5 (inner5Z5 u2 v2)) := by
  unfold inner10 inner2 inner5Z5
  have hfun : (fun r : Fin 10 =>
      Z20.mul (Z20.conj (Z20.mul (u1 ⟨r.val / 5, by omega⟩) (Z20.ofZ5 (u2 ⟨r.val % 5, by omega⟩))))
        (Z20.mul (v1 ⟨r.val / 5, by omega⟩) (Z20.ofZ5 (v2 ⟨r.val % 5, by omega⟩)))) =
      (fun r : Fin 10 =>
        Z20.mul
          (Z20.mul (Z20.conj (u1 ⟨r.val / 5, by omega⟩)) (v1 ⟨r.val / 5, by omega⟩))
          (Z20.ofZ5 (Z5.mul (Z5.conj (u2 ⟨r.val % 5, by omega⟩)) (v2 ⟨r.val % 5, by omega⟩)))) := by
    funext r
    rw [Z20.conj_mul, Z20.conj_ofZ5, Z20.ofZ5_mul]
    rw [Z20.mul_assoc, ← Z20.mul_assoc (Z20.ofZ5 _) (v1 _) (Z20.ofZ5 _)]
    rw [Z20.mul_comm (Z20.ofZ5 _) (v1 _), Z20.mul_assoc, ← Z20.mul_assoc]
  rw [hfun]
  rw [sum10_kron
    (fun q => Z20.mul (Z20.conj (u1 q)) (v1 q))
    (fun r => Z20.ofZ5 (Z5.mul (Z5.conj (u2 r)) (v2 r)))]
  rw [sum5_ofZ5]

theorem qBasis_orthonormal :
    ∀ (b : Fin 3) (c1 c2 : Fin 2),
      inner2 (qBasis b c1) (qBasis b c2) = if c1 = c2 then Z20.ofInt (qNormSq b) else Z20.zero := by
  decide

theorem qBasis_mutually_unbiased :
    ∀ (b1 b2 : Fin 3), b1 ≠ b2 → ∀ (c1 c2 : Fin 2),
      Z20.mul (Z20.ofInt 2) (Z20.absSq (inner2 (qBasis b1 c1) (qBasis b2 c2))) =
        Z20.ofInt (qNormSq b1 * qNormSq b2) := by
  decide

theorem vBasis_orthonormal :
    ∀ (b : Fin 3) (c1 c2 : Fin 5),
      inner5Z5 (vBasis b c1) (vBasis b c2) = if c1 = c2 then Z5.ofInt (vNormSq b) else Z5.zero := by
  decide

theorem vBasis_mutually_unbiased :
    ∀ (b1 b2 : Fin 3), b1 ≠ b2 → ∀ (c1 c2 : Fin 5),
      Z5.mul (Z5.ofInt 5) (Z5.absSq (inner5Z5 (vBasis b1 c1) (vBasis b2 c2))) =
        Z5.ofInt (vNormSq b1 * vNormSq b2) := by
  decide

private theorem z20_ofInt_mul_ofZ5_ofInt (x y : Int) :
    Z20.mul (Z20.ofInt x) (Z20.ofZ5 (Z5.ofInt y)) = Z20.ofInt (x * y) := by
  simp [Z20.ofInt, Z20.ofZ5, Z20.mul, Z5.ofInt, Z5.mul, Z5.sub, Z5.add, Z5.zero]

theorem d10Triple_orthonormal (b : Fin 3) (c1 c2 : Fin 10) :
    inner10 (d10Triple b c1) (d10Triple b c2) =
      if c1 = c2 then Z20.ofInt (d10NormSq b) else Z20.zero := by
  unfold d10Triple
  rw [inner10_kron, qBasis_orthonormal, vBasis_orthonormal]
  by_cases hc : c1 = c2
  · subst hc
    simp only [↓reduceIte, d10NormSq]
    exact z20_ofInt_mul_ofZ5_ofInt (qNormSq b) (vNormSq b)
  · have hneq : (⟨c1.val / 5, by omega⟩ : Fin 2) ≠ ⟨c2.val / 5, by omega⟩ ∨
        (⟨c1.val % 5, by omega⟩ : Fin 5) ≠ ⟨c2.val % 5, by omega⟩ := by
      by_cases hq : c1.val / 5 = c2.val / 5
      · right; intro hm
        apply hc; apply Fin.ext
        have hm' : c1.val % 5 = c2.val % 5 := congrArg Fin.val hm
        omega
      · left; intro hq'; exact hq (congrArg Fin.val hq')
    simp only [hc, ↓reduceIte]
    rcases hneq with hq | hr
    · simp only [hq, ↓reduceIte, Z20.zero_mul]
    · simp only [hr, ↓reduceIte]
      change Z20.mul _ Z20.zero = Z20.zero
      exact Z20.mul_zero _

theorem d10Triple_mutually_unbiased (b1 b2 : Fin 3) (hb : b1 ≠ b2) (c1 c2 : Fin 10) :
    Z20.mul (Z20.ofInt 10) (Z20.absSq (inner10 (d10Triple b1 c1) (d10Triple b2 c2))) =
      Z20.ofInt (d10NormSq b1 * d10NormSq b2) := by
  unfold d10Triple
  rw [inner10_kron, Z20.absSq_mul]
  have hofZ5_abs : ∀ z : Z5, Z20.absSq (Z20.ofZ5 z) = Z20.ofZ5 (Z5.absSq z) := by
    intro z; simp [Z20.absSq, Z5.absSq, Z20.conj_ofZ5, Z20.ofZ5_mul]
  rw [hofZ5_abs]
  have h10 : Z20.ofInt 10 = Z20.mul (Z20.ofInt 2) (Z20.ofZ5 (Z5.ofInt 5)) := by decide
  rw [h10]
  have hrearr :
      Z20.mul (Z20.mul (Z20.ofInt 2) (Z20.ofZ5 (Z5.ofInt 5)))
        (Z20.mul (Z20.absSq (inner2 (qBasis b1 ⟨c1.val / 5, by omega⟩) (qBasis b2 ⟨c2.val / 5, by omega⟩)))
          (Z20.ofZ5 (Z5.absSq (inner5Z5 (vBasis b1 ⟨c1.val % 5, by omega⟩) (vBasis b2 ⟨c2.val % 5, by omega⟩))))) =
      Z20.mul
        (Z20.mul (Z20.ofInt 2) (Z20.absSq (inner2 (qBasis b1 ⟨c1.val / 5, by omega⟩) (qBasis b2 ⟨c2.val / 5, by omega⟩))))
        (Z20.ofZ5 (Z5.mul (Z5.ofInt 5) (Z5.absSq (inner5Z5 (vBasis b1 ⟨c1.val % 5, by omega⟩) (vBasis b2 ⟨c2.val % 5, by omega⟩))))) := by
    rw [Z20.ofZ5_mul, Z20.mul_assoc, ← Z20.mul_assoc (Z20.ofZ5 (Z5.ofInt 5)) (Z20.absSq _) _]
    rw [Z20.mul_comm (Z20.ofZ5 (Z5.ofInt 5)) (Z20.absSq _), Z20.mul_assoc, ← Z20.mul_assoc]
  rw [hrearr, qBasis_mutually_unbiased b1 b2 hb, vBasis_mutually_unbiased b1 b2 hb]
  rw [z20_ofInt_mul_ofZ5_ofInt]
  unfold d10NormSq
  congr 1
  grind

-- Exact antiunitary action on factors and lifting to all 30 vectors

def kAction2 (w : Fin 2 → Z20) (i : Fin 2) : Z20 :=
  sum2 fun j => Z20.mul (qMat i j) (Z20.conj (w j))

def kAction5Z5 (w : Fin 5 → Z5) (i : Fin 5) : Z5 :=
  sum5Z5 fun j => Z5.mul (vMat i j) (Z5.conj (w j))

theorem kAction_kron (w1 : Fin 2 → Z20) (w2 : Fin 5 → Z5) (i : Fin 10) :
    kAction (fun j => Z20.mul (w1 ⟨j.val / 5, by omega⟩) (Z20.ofZ5 (w2 ⟨j.val % 5, by omega⟩))) i =
      Z20.mul (kAction2 w1 ⟨i.val / 5, by omega⟩) (Z20.ofZ5 (kAction5Z5 w2 ⟨i.val % 5, by omega⟩)) := by
  unfold kAction kAction2 kAction5Z5 uMat
  have hfun : (fun j : Fin 10 =>
      Z20.mul
        (Z20.mul (qMat ⟨i.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩)
          (Z20.ofZ5 (vMat ⟨i.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩)))
        (Z20.conj (Z20.mul (w1 ⟨j.val / 5, by omega⟩) (Z20.ofZ5 (w2 ⟨j.val % 5, by omega⟩))))) =
      (fun j : Fin 10 =>
        Z20.mul
          (Z20.mul (qMat ⟨i.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩) (Z20.conj (w1 ⟨j.val / 5, by omega⟩)))
          (Z20.ofZ5 (Z5.mul (vMat ⟨i.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩) (Z5.conj (w2 ⟨j.val % 5, by omega⟩))))) := by
    funext j
    rw [Z20.conj_mul, Z20.conj_ofZ5, Z20.ofZ5_mul]
    rw [Z20.mul_assoc, ← Z20.mul_assoc (Z20.ofZ5 _) (Z20.conj _) (Z20.ofZ5 _)]
    rw [Z20.mul_comm (Z20.ofZ5 _) (Z20.conj _), Z20.mul_assoc, ← Z20.mul_assoc]
  rw [hfun]
  rw [sum10_kron
    (fun q => Z20.mul (qMat ⟨i.val / 5, by omega⟩ q) (Z20.conj (w1 q)))
    (fun r => Z20.ofZ5 (Z5.mul (vMat ⟨i.val % 5, by omega⟩ r) (Z5.conj (w2 r))))]
  rw [sum5_ofZ5]

def piBasis (b : Fin 3) : Fin 3 :=
  match b.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨0, by decide⟩
  | _ => ⟨2, by decide⟩

def piQ (b : Fin 3) (q : Fin 2) : Fin 2 :=
  match b.val with
  | 0 | 1 => ⟨1 - q.val, by omega⟩
  | _ => q

def piR (b : Fin 3) (r : Fin 5) : Fin 5 :=
  match b.val with
  | 0 => ⟨(2 * r.val + 3) % 5, Nat.mod_lt _ (by decide)⟩
  | 1 => ⟨(3 * r.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
  | _ => ⟨(6 - r.val) % 5, Nat.mod_lt _ (by decide)⟩

def piCol (b : Fin 3) (c : Fin 10) : Fin 10 :=
  let q := piQ b ⟨c.val / 5, by omega⟩
  let r := piR b ⟨c.val % 5, by omega⟩
  ⟨5 * q.val + r.val, by omega⟩

/-- Exact induced permutation `pi30 : Fin 30 → Fin 30` on the 30 triple rays (`k = 10*b + c`). -/
def pi30 (k : Fin 30) : Fin 30 :=
  let b : Fin 3 := ⟨k.val / 10, by omega⟩
  let c : Fin 10 := ⟨k.val % 10, by omega⟩
  let b' := piBasis b
  let c' := piCol b c
  ⟨10 * b'.val + c'.val, by omega⟩

theorem pi30_involutive : ∀ k : Fin 30, pi30 (pi30 k) = k := by decide

/-- `pi30` has exactly 2 fixed points (`k = 23` and `k = 28`) and 14 disjoint 2-cycles. -/
theorem pi30_fixed_points :
    (List.finRange 30).filter (fun k => pi30 k == k) =
      [⟨23, by decide⟩, ⟨28, by decide⟩] := by
  decide

def qPhase (b : Fin 3) (q : Fin 2) : Z20 :=
  match b.val, q.val with
  | 0, 0 => Z20.one
  | 0, _ => Z20.neg Z20.one
  | 1, 0 => Z20.ofInt (-2)
  | 1, _ => Z20.ofInt 2
  | _, 0 => Z20.add Z20.one Z20.iUnit
  | _, _ => Z20.add Z20.one (Z20.neg Z20.iUnit)

def vPhase (b : Fin 3) (m : Fin 5) : Z5 :=
  match b.val with
  | 0 => Z5.neg (Z5.w5Pow ((3 * m.val + 4) % 5))
  | 1 => Z5.mul (Z5.ofInt (-5)) (Z5.w5Pow ((7 - m.val) % 5))
  | _ => Z5.neg (Z5.mul Z5.gauss5 (Z5.w5Pow ((4 * m.val * m.val + m.val) % 5)))

def d10Phase (b : Fin 3) (c : Fin 10) : Z20 :=
  Z20.mul (qPhase b ⟨c.val / 5, by omega⟩) (Z20.ofZ5 (vPhase b ⟨c.val % 5, by omega⟩))

def d10PhaseNormSq (b : Fin 3) : Int :=
  match b.val with
  | 0 => 1
  | 1 => 100
  | _ => 10

theorem kAction2_preserves_qBasis :
    ∀ (b : Fin 3) (q i : Fin 2),
      kAction2 (qBasis b q) i = Z20.mul (qPhase b q) (qBasis (piBasis b) (piQ b q) i) := by
  decide

theorem qPhase_absSq :
    ∀ (b : Fin 3) (q : Fin 2),
      Z20.absSq (qPhase b q) = Z20.ofInt (match b.val with | 0 => 1 | 1 => 4 | _ => 2) := by
  decide

theorem kAction5_preserves_vBasis :
    ∀ (b : Fin 3) (m i : Fin 5),
      kAction5Z5 (vBasis b m) i = Z5.mul (vPhase b m) (vBasis (piBasis b) (piR b m) i) := by
  decide

theorem vPhase_absSq :
    ∀ (b : Fin 3) (m : Fin 5),
      Z5.absSq (vPhase b m) = Z5.ofInt (match b.val with | 0 => 1 | 1 => 25 | _ => 5) := by
  decide

private theorem phase_norm_identities :
    ∀ b : Fin 3,
      (match b.val with | 0 => (1 : Int) | 1 => 4 | _ => 2) *
        (match b.val with | 0 => (1 : Int) | 1 => 25 | _ => 5) = d10PhaseNormSq b ∧
      d10PhaseNormSq b * d10NormSq (piBasis b) = 10 * d10NormSq b := by
  decide

/-- Full `10x10` triple preservation theorem: `K` maps every ray `(b, c)` of the canonical
`d = 10` 3-MUB triple onto `(piBasis b, piCol b c)` up to an exact unimodular phase
(scaled consistently with `tilde_U = sqrt(10) U` and column norms `d10NormSq`). -/
theorem kAction_preserves_d10Triple (b : Fin 3) (c i : Fin 10) :
    kAction (d10Triple b c) i =
      Z20.mul (d10Phase b c) (d10Triple (piBasis b) (piCol b c) i) ∧
    Z20.absSq (d10Phase b c) = Z20.ofInt (d10PhaseNormSq b) ∧
    d10PhaseNormSq b * d10NormSq (piBasis b) = 10 * d10NormSq b := by
  refine ⟨?_, ?_, (phase_norm_identities b).2⟩
  · unfold d10Triple d10Phase
    rw [kAction_kron, kAction2_preserves_qBasis, kAction5_preserves_vBasis, Z20.ofZ5_mul]
    have hq : (⟨(piCol b c).val / 5, by omega⟩ : Fin 2) = piQ b ⟨c.val / 5, by omega⟩ := by
      unfold piCol; apply Fin.ext; dsimp only; omega
    have hr : (⟨(piCol b c).val % 5, by omega⟩ : Fin 5) = piR b ⟨c.val % 5, by omega⟩ := by
      unfold piCol; apply Fin.ext; dsimp only; omega
    rw [hq, hr]
    rw [Z20.mul_assoc, ← Z20.mul_assoc (qBasis _ _ _) (Z20.ofZ5 (vPhase _ _)) _]
    rw [Z20.mul_comm (qBasis _ _ _) (Z20.ofZ5 (vPhase _ _)), Z20.mul_assoc, ← Z20.mul_assoc]
  · unfold d10Phase
    rw [Z20.absSq_mul]
    have hofZ5_abs : ∀ z : Z5, Z20.absSq (Z20.ofZ5 z) = Z20.ofZ5 (Z5.absSq z) := by
      intro z; simp [Z20.absSq, Z5.absSq, Z20.conj_ofZ5, Z20.ofZ5_mul]
    rw [hofZ5_abs, qPhase_absSq, vPhase_absSq, z20_ofInt_mul_ofZ5_ofInt, (phase_norm_identities b).1]

/-- Feasibility wall functional over the 30 overlap probabilities `p : Fin 30 → Rat`:
`f(p) = 1 - (10/9) * sum_{k=0}^{29} (p_k - 1/10)^2`. -/
def feasibilityWall30 (p : Fin 30 → Rat) : Rat :=
  (1 : Rat) - (10 / 9 : Rat) *
    ((List.finRange 30).map fun k => (p k - 1 / 10) * (p k - 1 / 10)).sum

private theorem list_perm_sum_rat {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Rat) :
    (l1.map f).sum = (l2.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l =>
    simp only [List.map_cons, List.sum_cons]
    grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact h.1 (hinj b a hfb ▸ hb)

private theorem pi30_list_perm : ((List.finRange 30).map pi30).Perm (List.finRange 30) := by
  have hnd1 : ((List.finRange 30).map pi30).Nodup := by
    apply nodup_map_of_inj
    · intro a b hab
      have := congrArg pi30 hab
      rwa [pi30_involutive, pi30_involutive] at this
    · exact List.nodup_finRange 30
  have hnd2 : (List.finRange 30).Nodup := List.nodup_finRange 30
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro k
  constructor
  · intro _; exact List.mem_finRange k
  · intro _
    exact List.mem_map.mpr ⟨pi30 k, List.mem_finRange (pi30 k), pi30_involutive k⟩

/-- Exact `K`-invariance of the `d = 10` feasibility wall functional:
reindexing probabilities by the involution `pi30` preserves `feasibilityWall30` identically. -/
theorem feasibilityWall30_invariant_under_pi30 (p : Fin 30 → Rat) :
    feasibilityWall30 (fun k => p (pi30 k)) = feasibilityWall30 p := by
  unfold feasibilityWall30
  congr 1
  congr 1
  let t (k : Fin 30) : Rat := (p k - 1 / 10) * (p k - 1 / 10)
  have hmap : ((List.finRange 30).map fun k => t (pi30 k)) =
      (((List.finRange 30).map pi30).map t) := by
    rw [List.map_map]; rfl
  change ((List.finRange 30).map fun k => t (pi30 k)).sum = ((List.finRange 30).map t).sum
  rw [hmap]
  exact list_perm_sum_rat pi30_list_perm t

-- ============================================================================
-- Section 4: Exact Real Fixed-Locus Dimension d of 2d (d = 10 => 10 of 20)
-- ============================================================================

/-- `2d`-index split into real part (`0..d-1`) and imaginary part (`d..2d-1`). -/
def realSum {n : Nat} (f : Fin n → Rat) : Rat :=
  ((List.finRange n).map f).sum

def matMulRat {n : Nat} (M N : Fin n → Fin n → Rat) (i j : Fin n) : Rat :=
  realSum fun k => M i k * N k j

def matIdRat {n : Nat} (i j : Fin n) : Rat :=
  if i = j then 1 else 0

def matAddRat {n : Nat} (M N : Fin n → Fin n → Rat) (i j : Fin n) : Rat :=
  M i j + N i j

def matSubRat {n : Nat} (M N : Fin n → Fin n → Rat) (i j : Fin n) : Rat :=
  M i j - N i j

def matScaleRat {n : Nat} (c : Rat) (M : Fin n → Fin n → Rat) (i j : Fin n) : Rat :=
  c * M i j

def matTraceRat {n : Nat} (M : Fin n → Fin n → Rat) : Rat :=
  realSum fun i => M i i

def matVecRat {n : Nat} (M : Fin n → Fin n → Rat) (v : Fin n → Rat) (i : Fin n) : Rat :=
  realSum fun j => M i j * v j

/-- Block matrix `[[X, Y], [Z, W]]` of size `(d + d) × (d + d)`. -/
def blockMat {d : Nat} (X Y Z W : Fin d → Fin d → Rat) (i j : Fin (d + d)) : Rat :=
  if hi : i.val < d then
    if hj : j.val < d then X ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else Y ⟨i.val, hi⟩ ⟨j.val - d, by omega⟩
  else
    if hj : j.val < d then Z ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩
    else W ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩

/-- Real representation `K_R = [[A, B], [B, -A]]` of `K(w) = (A + i B) conj(w)`. -/
def realAntiunitary {d : Nat} (A B : Fin d → Fin d → Rat) : Fin (d + d) → Fin (d + d) → Rat :=
  blockMat A B B (fun i j => -A i j)

/-- Complex structure `J = [[0, -I_d], [I_d, 0]]` representing multiplication by `i`. -/
def complexStructure {d : Nat} : Fin (d + d) → Fin (d + d) → Rat :=
  blockMat (fun _ _ => 0) (fun i j => -matIdRat i j) matIdRat (fun _ _ => 0)

def negMat {n : Nat} (M : Fin n → Fin n → Rat) (i j : Fin n) : Rat := -M i j

/-- Real `+1` and `-1` eigenprojectors `P_+ = (I + K_R)/2` and `P_- = (I - K_R)/2`. -/
def fixProjector {d : Nat} (A B : Fin d → Fin d → Rat) : Fin (d + d) → Fin (d + d) → Rat :=
  matScaleRat (1 / 2) (matAddRat matIdRat (realAntiunitary A B))

def antiFixProjector {d : Nat} (A B : Fin d → Fin d → Rat) : Fin (d + d) → Fin (d + d) → Rat :=
  matScaleRat (1 / 2) (matSubRat matIdRat (realAntiunitary A B))

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Rat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem list_sum_map_neg {α : Type} (l : List α) (f : α → Rat) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem list_sum_map_mul_left {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem realSum_split {d : Nat} (f : Fin (d + d) → Rat) :
    realSum f =
      realSum (fun k : Fin d => f ⟨k.val, by omega⟩) +
      realSum (fun k : Fin d => f ⟨d + k.val, by omega⟩) := by
  unfold realSum
  have hsplit : ∀ m : Nat, ∀ (g : Fin (d + m) → Rat),
      ((List.finRange (d + m)).map g).sum =
      ((List.finRange d).map fun k => g ⟨k.val, by omega⟩).sum +
      ((List.finRange m).map fun k => g ⟨d + k.val, by omega⟩).sum := by
    intro m
    induction m with
    | zero =>
      intro g
      simp only [List.finRange_zero, List.map_nil, List.sum_nil]
      have hcongr : (fun k : Fin d => g ⟨k.val, by omega⟩) = g := by
        funext k; rfl
      rw [hcongr]
      grind
    | succ k ih =>
      intro g
      change ((List.finRange ((d + k) + 1)).map g).sum =
        ((List.finRange d).map fun x => g ⟨x.val, by omega⟩).sum +
        ((List.finRange (k + 1)).map fun x => g ⟨d + x.val, by omega⟩).sum
      rw [List.finRange_succ_last (n := d + k), List.finRange_succ_last (n := k)]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.map_map]
      have h1 := ih (fun x : Fin (d + k) => g x.castSucc)
      have hl : (List.map (g ∘ Fin.castSucc) (List.finRange (d + k))).sum =
          ((List.finRange d).map fun x => g ⟨x.val, by omega⟩).sum +
          ((List.finRange k).map fun x => g ⟨d + x.val, by omega⟩).sum := by
        simpa [Function.comp_def] using h1
      rw [hl]
      have hr : (List.map ((fun x : Fin (k + 1) => g ⟨d + x.val, by omega⟩) ∘ Fin.castSucc) (List.finRange k)).sum =
          ((List.finRange k).map fun x => g ⟨d + x.val, by omega⟩).sum := by
        rfl
      rw [hr]
      have hlast : g (Fin.last (d + k)) = g ⟨d + (Fin.last k).val, by omega⟩ :=
        congrArg g (Fin.ext rfl)
      rw [hlast]
      grind
  exact hsplit d f

private theorem realSum_const_one (n : Nat) :
    realSum (fun _ : Fin n => (1 : Rat)) = (n : Rat) := by
  unfold realSum
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.finRange_succ_last, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map, Function.comp_def]
    rw [ih]
    grind

private theorem blockMat_mul {d : Nat} (X1 Y1 Z1 W1 X2 Y2 Z2 W2 : Fin d → Fin d → Rat)
    (i j : Fin (d + d)) :
    matMulRat (blockMat X1 Y1 Z1 W1) (blockMat X2 Y2 Z2 W2) i j =
      blockMat
        (matAddRat (matMulRat X1 X2) (matMulRat Y1 Z2))
        (matAddRat (matMulRat X1 Y2) (matMulRat Y1 W2))
        (matAddRat (matMulRat Z1 X2) (matMulRat W1 Z2))
        (matAddRat (matMulRat Z1 Y2) (matMulRat W1 W2)) i j := by
  unfold matMulRat
  rw [realSum_split]
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat]
    congr 1
    · congr 1; funext k; simp [k.isLt]
    · congr 1; funext k
      have hk : ¬ (d + k.val < d) := by omega
      have hsub : (⟨d + k.val - d, by omega⟩ : Fin d) = k := Fin.ext (by dsimp only; omega)
      simp only [hk, ↓reduceDIte, hsub]
  · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat]
    congr 1
    · congr 1; funext k; simp [k.isLt]
    · congr 1; funext k
      have hk : ¬ (d + k.val < d) := by omega
      have hsub : (⟨d + k.val - d, by omega⟩ : Fin d) = k := Fin.ext (by dsimp only; omega)
      simp only [hk, ↓reduceDIte, hsub]
  · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat]
    congr 1
    · congr 1; funext k; simp [k.isLt]
    · congr 1; funext k
      have hk : ¬ (d + k.val < d) := by omega
      have hsub : (⟨d + k.val - d, by omega⟩ : Fin d) = k := Fin.ext (by dsimp only; omega)
      simp only [hk, ↓reduceDIte, hsub]
  · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat]
    congr 1
    · congr 1; funext k; simp [k.isLt]
    · congr 1; funext k
      have hk : ¬ (d + k.val < d) := by omega
      have hsub : (⟨d + k.val - d, by omega⟩ : Fin d) = k := Fin.ext (by dsimp only; omega)
      simp only [hk, ↓reduceDIte, hsub]

private theorem matMulRat_zero_left {n : Nat} (M : Fin n → Fin n → Rat) (i j : Fin n) :
    matMulRat (fun _ _ => 0) M i j = 0 := by
  unfold matMulRat realSum
  have h0 : ∀ l : List (Fin n), (l.map fun k => (0 : Rat) * M k j).sum = 0 := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  exact h0 _

private theorem matMulRat_zero_right {n : Nat} (M : Fin n → Fin n → Rat) (i j : Fin n) :
    matMulRat M (fun _ _ => 0) i j = 0 := by
  unfold matMulRat realSum
  have h0 : ∀ l : List (Fin n), (l.map fun k => M i k * (0 : Rat)).sum = 0 := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  exact h0 _

private theorem matMulRat_id_left {n : Nat} (M : Fin n → Fin n → Rat) (i j : Fin n) :
    matMulRat matIdRat M i j = M i j := by
  unfold matMulRat realSum matIdRat
  have hdelta : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      (l.map fun k => (if i = k then (1 : Rat) else 0) * M k j).sum = M i j := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hia : i = a
      · subst hia
        have hrest : (tl.map fun k => (if i = k then (1 : Rat) else 0) * M k j).sum = 0 := by
          have hnot : ∀ k ∈ tl, i ≠ k := fun k hk heq => hnd.1 (heq ▸ hk)
          clear ih hmem hnd
          induction tl with
          | nil => simp
          | cons b ys ihy =>
            simp only [List.map_cons, List.sum_cons]
            have hne : i ≠ b := hnot b (by simp)
            rw [ihy (fun k hk => hnot k (by simp [hk]))]
            simp only [hne, ↓reduceIte]
            grind
        rw [hrest]
        simp only [↓reduceIte]
        grind
      · have hmem' : i ∈ tl := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact absurd rfl hia
          · exact ht
        rw [ih hnd.2 hmem']
        simp only [hia, ↓reduceIte]
        grind
  exact hdelta (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

private theorem matMulRat_id_right {n : Nat} (M : Fin n → Fin n → Rat) (i j : Fin n) :
    matMulRat M matIdRat i j = M i j := by
  unfold matMulRat realSum matIdRat
  have hdelta : ∀ (l : List (Fin n)), l.Nodup → j ∈ l →
      (l.map fun k => M i k * (if k = j then (1 : Rat) else 0)).sum = M i j := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases haj : a = j
      · subst haj
        have hrest : (tl.map fun k => M i k * (if k = a then (1 : Rat) else 0)).sum = 0 := by
          have hnot : ∀ k ∈ tl, k ≠ a := fun k hk heq => hnd.1 (heq ▸ hk)
          clear ih hmem hnd
          induction tl with
          | nil => simp
          | cons b ys ihy =>
            simp only [List.map_cons, List.sum_cons]
            have hne : b ≠ a := hnot b (by simp)
            rw [ihy (fun k hk => hnot k (by simp [hk]))]
            simp only [hne, ↓reduceIte]
            grind
        rw [hrest]
        simp only [↓reduceIte]
        grind
      · have hmem' : j ∈ tl := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact absurd rfl haj
          · exact ht
        rw [ih hnd.2 hmem']
        simp only [haj, ↓reduceIte]
        grind
  exact hdelta (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)

private theorem matMulRat_neg_left {n : Nat} (M N : Fin n → Fin n → Rat) (i j : Fin n) :
    matMulRat (fun r c => -M r c) N i j = -matMulRat M N i j := by
  unfold matMulRat realSum
  have h1 : (fun k => -M i k * N k j) = (fun k => -(M i k * N k j)) := by
    funext k; grind
  rw [h1, list_sum_map_neg]

private theorem matMulRat_neg_right {n : Nat} (M N : Fin n → Fin n → Rat) (i j : Fin n) :
    matMulRat M (fun r c => -N r c) i j = -matMulRat M N i j := by
  unfold matMulRat realSum
  have h1 : (fun k => M i k * -N k j) = (fun k => -(M i k * N k j)) := by
    funext k; grind
  rw [h1, list_sum_map_neg]

/-- Negated complex-structure map `v ↦ -J v`, the explicit two-sided inverse of `v ↦ J v`. -/
def negJ {d : Nat} (v : Fin (d + d) → Rat) : Fin (d + d) → Rat :=
  fun i => -(matVecRat complexStructure v i)

private theorem matVecRat_assoc {n : Nat} (M N : Fin n → Fin n → Rat)
    (u : Fin n → Rat) (i : Fin n) :
    matVecRat M (matVecRat N u) i = matVecRat (matMulRat M N) u i := by
  unfold matVecRat matMulRat realSum
  have hswap : ∀ (l1 l2 : List (Fin n)) (F : Fin n → Fin n → Rat),
      (l1.map fun a => (l2.map fun b => F a b).sum).sum =
      (l2.map fun b => (l1.map fun a => F a b).sum).sum := by
    intro l1 l2 F
    induction l1 with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      clear F
      induction l2 with
      | nil => simp
      | cons b ys ihy =>
        rw [List.map_cons, List.sum_cons, ← ihy]
        grind
    | cons a xs ihx =>
      simp only [List.map_cons, List.sum_cons, ihx, list_sum_map_add]
  have h1 : (fun j => M i j * ((List.finRange n).map fun k => N j k * u k).sum) =
      (fun j => ((List.finRange n).map fun k => M i j * (N j k * u k)).sum) := by
    funext j; exact (list_sum_map_mul_left _ _ _).symm
  rw [h1, hswap]
  congr 1
  apply List.map_congr_left
  intro k _
  have h2 : (fun j => M i j * (N j k * u k)) = (fun j => u k * (M i j * N j k)) := by
    funext j; grind
  rw [h2, list_sum_map_mul_left]
  grind

private theorem matVecRat_neg_vec {n : Nat} (M : Fin n → Fin n → Rat)
    (u : Fin n → Rat) (i : Fin n) :
    matVecRat M (fun k => -u k) i = -matVecRat M u i := by
  unfold matVecRat realSum
  have hf : (fun j => M i j * -u j) = (fun j => -(M i j * u j)) := by
    funext j; grind
  rw [hf, list_sum_map_neg]

private theorem matVecRat_id_left {n : Nat} (u : Fin n → Rat) (i : Fin n) :
    matVecRat matIdRat u i = u i := by
  unfold matVecRat realSum matIdRat
  have hdelta : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      (l.map fun k => (if i = k then (1 : Rat) else 0) * u k).sum = u i := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hia : i = a
      · subst hia
        have hrest : (tl.map fun k => (if i = k then (1 : Rat) else 0) * u k).sum = 0 := by
          have hnot : ∀ k ∈ tl, i ≠ k := fun k hk heq => hnd.1 (heq ▸ hk)
          clear ih hmem hnd
          induction tl with
          | nil => simp
          | cons b ys ihy =>
            simp only [List.map_cons, List.sum_cons]
            have hne : i ≠ b := hnot b (by simp)
            rw [ihy (fun k hk => hnot k (by simp [hk]))]
            simp only [hne, ↓reduceIte]
            grind
        rw [hrest]
        simp only [↓reduceIte]
        grind
      · have hmem' : i ∈ tl := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact absurd rfl hia
          · exact ht
        rw [ih hnd.2 hmem']
        simp only [hia, ↓reduceIte]
        grind
  exact hdelta (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

/-- Complex structure satisfies `J^2 = -I_{2d}` over `Rat`. -/
theorem jMat_sq_neg_id {d : Nat} (i j : Fin (d + d)) :
    matMulRat (complexStructure (d := d)) (complexStructure (d := d)) i j = -matIdRat i j := by
  unfold complexStructure
  rw [blockMat_mul]
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat,
      matMulRat_zero_right, matMulRat_id_right, matIdRat]
    have hiff : (⟨i.val, hi⟩ : Fin d) = ⟨j.val, hj⟩ ↔ i = j := by
      constructor <;> intro h <;> apply Fin.ext <;> simpa using congrArg Fin.val h
    by_cases heq : i = j <;> simp [heq, hiff] <;> grind
  · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat,
      matMulRat_zero_left, matMulRat_zero_right, matIdRat]
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [hne]; grind
  · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat,
      matMulRat_zero_left, matMulRat_zero_right, matIdRat]
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [hne]; grind
  · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat,
      matMulRat_zero_right, matMulRat_id_left, matMulRat_neg_right, matIdRat]
    have hiff : (⟨i.val - d, by omega⟩ : Fin d) = ⟨j.val - d, by omega⟩ ↔ i = j := by
      constructor
      · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega
      · intro h; subst h; rfl
    by_cases heq : i = j
    · subst heq; simp; grind
    · have hne' : (⟨i.val - d, by omega⟩ : Fin d) ≠ ⟨j.val - d, by omega⟩ := fun h => heq (hiff.mp h)
      simp [heq, hne']; grind

/-- Explicit two-sided inverse identities `negJ (J v) = v` and `J (negJ v) = v` from `J^2 = -I`. -/
theorem negJ_complexStructure_bijection {d : Nat} (v : Fin (d + d) → Rat) :
    negJ (matVecRat complexStructure v) = v ∧
    matVecRat complexStructure (negJ v) = v := by
  have hsq : ∀ i, matVecRat complexStructure (matVecRat complexStructure v) i = -v i := by
    intro i
    rw [matVecRat_assoc]
    have hneg : matVecRat (matMulRat complexStructure complexStructure) v i =
        -matVecRat matIdRat v i := by
      unfold matVecRat realSum
      have hf : (fun j => matMulRat complexStructure complexStructure i j * v j) =
          (fun j => -(matIdRat i j * v j)) := by
        funext j; rw [jMat_sq_neg_id i j]; grind
      rw [hf, list_sum_map_neg]
    rw [hneg, matVecRat_id_left]
  constructor
  · funext i
    unfold negJ
    rw [hsq i]
    grind
  · funext i
    unfold negJ
    rw [matVecRat_neg_vec, hsq i]
    grind

/-- General algebraic `2d`-dimensional identity over `Rat`: for any `d`-dimensional symmetric
complex unitary `U = A + i B` (`A^T = A, B^T = B, A^2 + B^2 = I_d, A B = B A`), the `2d × 2d`
real operator `K_R = [[A, B], [B, -A]]` is a traceless symmetric involution anticommuting with
`J` (`J^2 = -I`), its `+1` and `-1` eigenprojectors `P_+`, `P_-` satisfy `tr(P_+) = tr(P_-) = d`,
and `J` / `negJ` form a two-sided bijection `Fix(K_R) <-> AntiFix(K_R)`. -/
theorem real_antiunitary_fixed_locus_dim_half {d : Nat}
    (A B : Fin d → Fin d → Rat)
    (hAsym : ∀ i j, A i j = A j i)
    (hBsym : ∀ i j, B i j = B j i)
    (hUnitary : ∀ i j, matMulRat A A i j + matMulRat B B i j = matIdRat i j)
    (hComm : ∀ i j, matMulRat A B i j = matMulRat B A i j) :
    (∀ i j, realAntiunitary A B i j = realAntiunitary A B j i) ∧
    (∀ i j, matMulRat (realAntiunitary A B) (realAntiunitary A B) i j = matIdRat i j) ∧
    (matTraceRat (realAntiunitary A B) = 0) ∧
    (∀ i j, matMulRat (realAntiunitary A B) complexStructure i j =
      -matMulRat complexStructure (realAntiunitary A B) i j) ∧
    (∀ i j, matMulRat (fixProjector A B) (fixProjector A B) i j = fixProjector A B i j) ∧
    (∀ i j, matMulRat (antiFixProjector A B) (antiFixProjector A B) i j = antiFixProjector A B i j) ∧
    (∀ i j, matMulRat (fixProjector A B) (antiFixProjector A B) i j = 0) ∧
    (∀ i j, fixProjector A B i j + antiFixProjector A B i j = matIdRat i j) ∧
    (matTraceRat (fixProjector A B) = (d : Rat)) ∧
    (matTraceRat (antiFixProjector A B) = (d : Rat)) ∧
    (∀ v : Fin (d + d) → Rat,
      matVecRat (realAntiunitary A B) v = v →
      matVecRat (realAntiunitary A B) (matVecRat complexStructure v) =
        fun i => -(matVecRat complexStructure v i)) ∧
    (∀ w : Fin (d + d) → Rat,
      matVecRat (realAntiunitary A B) w = (fun i => -w i) →
      matVecRat (realAntiunitary A B) (negJ w) = negJ w) := by
  have hSym : ∀ i j, realAntiunitary A B i j = realAntiunitary A B j i := by
    intro i j
    unfold realAntiunitary blockMat
    by_cases hi : i.val < d <;> by_cases hj : j.val < d
    · simp only [hi, hj, ↓reduceDIte]; exact hAsym _ _
    · simp only [hi, hj, ↓reduceDIte]; exact hBsym _ _
    · simp only [hi, hj, ↓reduceDIte]; exact hBsym _ _
    · simp only [hi, hj, ↓reduceDIte]; rw [hAsym]
  have hSq : ∀ i j, matMulRat (realAntiunitary A B) (realAntiunitary A B) i j = matIdRat i j := by
    intro i j
    unfold realAntiunitary
    rw [blockMat_mul]
    by_cases hi : i.val < d <;> by_cases hj : j.val < d
    · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat, hUnitary, matIdRat]
      have hiff : (⟨i.val, hi⟩ : Fin d) = ⟨j.val, hj⟩ ↔ i = j := by
        constructor <;> intro h <;> apply Fin.ext <;> simpa using congrArg Fin.val h
      by_cases heq : i = j <;> simp [heq, hiff]
    · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat, matMulRat_neg_right, matIdRat]
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [hComm]; simp only [hne, ↓reduceIte]; grind
    · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat, matMulRat_neg_left, matIdRat]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [hComm]; simp only [hne, ↓reduceIte]; grind
    · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat, matMulRat_neg_left, matMulRat_neg_right]
      have hneg : -( -matMulRat A A ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩) =
          matMulRat A A ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩ := by grind
      rw [hneg]
      have hsum : matMulRat B B ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩ +
          matMulRat A A ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩ =
          matIdRat (n := d) ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩ := by
        rw [← hUnitary ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩]; grind
      rw [hsum]
      unfold matIdRat
      have hiff : (⟨i.val - d, by omega⟩ : Fin d) = ⟨j.val - d, by omega⟩ ↔ i = j := by
        constructor
        · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega
        · intro h; subst h; rfl
      by_cases heq : i = j
      · subst heq
        simp only [↓reduceIte]
      · have hne' : (⟨i.val - d, by omega⟩ : Fin d) ≠ ⟨j.val - d, by omega⟩ := fun h => heq (hiff.mp h)
        simp only [heq, hne', ↓reduceIte]
  have hTr : matTraceRat (realAntiunitary A B) = 0 := by
    unfold matTraceRat realAntiunitary
    rw [realSum_split]
    have h1 : realSum (fun k : Fin d => blockMat A B B (fun r c => -A r c) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩) =
        realSum (fun k : Fin d => A k k) := by
      congr 1; funext k; simp [blockMat, k.isLt]
    have h2 : realSum (fun k : Fin d => blockMat A B B (fun r c => -A r c) ⟨d + k.val, by omega⟩ ⟨d + k.val, by omega⟩) =
        -realSum (fun k : Fin d => A k k) := by
      unfold realSum
      have hf : (fun k : Fin d => blockMat A B B (fun r c => -A r c) ⟨d + k.val, by omega⟩ ⟨d + k.val, by omega⟩) =
          (fun k : Fin d => -A k k) := by
        funext k
        have hk : ¬ (d + k.val < d) := by omega
        have hsub : (⟨d + k.val - d, by omega⟩ : Fin d) = k := Fin.ext (by dsimp only; omega)
        simp only [blockMat, hk, ↓reduceDIte, hsub]
      rw [hf, list_sum_map_neg]
    rw [h1, h2]; grind
  have hAnti : ∀ i j, matMulRat (realAntiunitary A B) complexStructure i j =
      -matMulRat complexStructure (realAntiunitary A B) i j := by
    intro i j
    unfold realAntiunitary complexStructure
    rw [blockMat_mul, blockMat_mul]
    by_cases hi : i.val < d <;> by_cases hj : j.val < d
    · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat,
        matMulRat_zero_left, matMulRat_zero_right, matMulRat_id_left, matMulRat_id_right,
        matMulRat_neg_left]
      grind
    · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat,
        matMulRat_zero_left, matMulRat_zero_right, matMulRat_id_left, matMulRat_id_right,
        matMulRat_neg_left, matMulRat_neg_right]
      grind
    · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat,
        matMulRat_zero_left, matMulRat_zero_right, matMulRat_id_left, matMulRat_id_right]
      grind
    · simp only [blockMat, hi, hj, ↓reduceDIte, matAddRat,
        matMulRat_zero_left, matMulRat_zero_right, matMulRat_id_left, matMulRat_id_right,
        matMulRat_neg_right]
      grind
  -- Linear-combination helper for projector products (c1 * I + c2 * K_R)(d1 * I + d2 * K_R).
  have hLinMul : ∀ (c1 c2 d1 d2 : Rat) (i j : Fin (d + d)),
      matMulRat (fun r c => c1 * matIdRat r c + c2 * realAntiunitary A B r c)
                (fun r c => d1 * matIdRat r c + d2 * realAntiunitary A B r c) i j =
        (c1 * d1 + c2 * d2) * matIdRat i j + (c1 * d2 + c2 * d1) * realAntiunitary A B i j := by
    intro c1 c2 d1 d2 i j
    unfold matMulRat realSum
    have hexp : (fun k => (c1 * matIdRat i k + c2 * realAntiunitary A B i k) *
          (d1 * matIdRat k j + d2 * realAntiunitary A B k j)) =
        (fun k =>
          (c1 * d1 * (matIdRat i k * matIdRat k j) + c1 * d2 * (matIdRat i k * realAntiunitary A B k j)) +
          (c2 * d1 * (realAntiunitary A B i k * matIdRat k j) + c2 * d2 * (realAntiunitary A B i k * realAntiunitary A B k j))) := by
      funext k; grind
    rw [hexp, list_sum_map_add, list_sum_map_add, list_sum_map_add,
      list_sum_map_mul_left, list_sum_map_mul_left, list_sum_map_mul_left, list_sum_map_mul_left]
    change (c1 * d1 * matMulRat matIdRat matIdRat i j +
            c1 * d2 * matMulRat matIdRat (realAntiunitary A B) i j) +
           (c2 * d1 * matMulRat (realAntiunitary A B) matIdRat i j +
            c2 * d2 * matMulRat (realAntiunitary A B) (realAntiunitary A B) i j) = _
    rw [matMulRat_id_left, matMulRat_id_left, matMulRat_id_right, hSq]
    grind
  have hPpEq : fixProjector A B =
      fun r c => (1 / 2 : Rat) * matIdRat r c + (1 / 2 : Rat) * realAntiunitary A B r c := by
    funext r c; simp only [fixProjector, matScaleRat, matAddRat]; grind
  have hPmEq : antiFixProjector A B =
      fun r c => (1 / 2 : Rat) * matIdRat r c + (-1 / 2 : Rat) * realAntiunitary A B r c := by
    funext r c; simp only [antiFixProjector, matScaleRat, matSubRat]; grind
  have hTrId : matTraceRat (matIdRat (n := d + d)) = (2 * d : Rat) := by
    unfold matTraceRat matIdRat
    have h1 : (fun i : Fin (d + d) => if i = i then (1 : Rat) else 0) = fun _ => 1 := by
      funext i; simp
    rw [h1, realSum_const_one (d + d)]
    grind
  refine ⟨hSym, hSq, hTr, hAnti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [hPpEq, hLinMul]; grind
  · intro i j; rw [hPmEq, hLinMul]; grind
  · intro i j; rw [hPpEq, hPmEq, hLinMul]; grind
  · intro i j; rw [hPpEq, hPmEq]; grind
  · rw [hPpEq]; unfold matTraceRat realSum
    rw [list_sum_map_add, list_sum_map_mul_left, list_sum_map_mul_left]
    change (1 / 2 : Rat) * matTraceRat (matIdRat (n := d + d)) +
           (1 / 2 : Rat) * matTraceRat (realAntiunitary A B) = (d : Rat)
    rw [hTrId, hTr]; grind
  · rw [hPmEq]; unfold matTraceRat realSum
    rw [list_sum_map_add, list_sum_map_mul_left, list_sum_map_mul_left]
    change (1 / 2 : Rat) * matTraceRat (matIdRat (n := d + d)) +
           (-1 / 2 : Rat) * matTraceRat (realAntiunitary A B) = (d : Rat)
    rw [hTrId, hTr]; grind
  · intro v hv
    funext i
    rw [matVecRat_assoc (realAntiunitary A B) complexStructure v i]
    have hneg : matVecRat (matMulRat (realAntiunitary A B) complexStructure) v i =
        -matVecRat (matMulRat complexStructure (realAntiunitary A B)) v i := by
      unfold matVecRat realSum
      have hf : (fun j => matMulRat (realAntiunitary A B) complexStructure i j * v j) =
          (fun j => -(matMulRat complexStructure (realAntiunitary A B) i j * v j)) := by
        funext j; rw [hAnti i j]; grind
      rw [hf, list_sum_map_neg]
    rw [hneg, ← matVecRat_assoc complexStructure (realAntiunitary A B) v i, hv]
  · intro w hw
    funext i
    unfold negJ
    rw [matVecRat_neg_vec, matVecRat_assoc (realAntiunitary A B) complexStructure w i]
    have hneg : matVecRat (matMulRat (realAntiunitary A B) complexStructure) w i =
        -matVecRat (matMulRat complexStructure (realAntiunitary A B)) w i := by
      unfold matVecRat realSum
      have hf : (fun j => matMulRat (realAntiunitary A B) complexStructure i j * w j) =
          (fun j => -(matMulRat complexStructure (realAntiunitary A B) i j * w j)) := by
        funext j; rw [hAnti i j]; grind
      rw [hf, list_sum_map_neg]
    rw [hneg, ← matVecRat_assoc complexStructure (realAntiunitary A B) w i, hw, matVecRat_neg_vec]
    grind

/-- Specialization to `d = 10`: ambient real dimension `20`, fixed-locus real dimension `10`,
and normalized fixed-locus ray DOF `9` (halving generic `CP^9`'s `18` real DOF). -/
theorem d10_real_fixed_locus_dimension_summary :
    (10 + 10 = 20) ∧ (20 / 2 = 10) ∧ (10 - 1 = 9) ∧ (2 * 10 - 2 = 18) ∧ (18 / 2 = 9) := by
  decide

-- ============================================================================
-- Section 5: Unitary-Only Negative Controls & Typed Terms Refutation
-- ============================================================================

def uAction5Z5 (w : Fin 5 → Z5) (i : Fin 5) : Z5 :=
  sum5Z5 fun j => Z5.mul (vMat i j) (w j)

/-- Negative control 1 (quint factor): applying `V_2966` unitarily (WITHOUT conjugation)
to `(Q_1)_0` maps it outside `{Z_5, Q_0, Q_1}` — every squared overlap is exactly `1/5` of alignment! -/
theorem unitary_vMat_breaks_q1 :
    ∀ (b : Fin 3) (c : Fin 5),
      Z5.mul (Z5.ofInt 5) (Z5.absSq (inner5Z5 (vBasis b c) (uAction5Z5 (vBasis ⟨2, by decide⟩ ⟨0, by decide⟩)))) =
        Z5.ofInt (vNormSq b * 25) ∧
      Z5.absSq (inner5Z5 (vBasis b c) (uAction5Z5 (vBasis ⟨2, by decide⟩ ⟨0, by decide⟩))) ≠
        Z5.ofInt (vNormSq b * 25) := by
  decide

theorem uAction_kron (w1 : Fin 2 → Z20) (w2 : Fin 5 → Z5) (i : Fin 10) :
    uAction (fun j => Z20.mul (w1 ⟨j.val / 5, by omega⟩) (Z20.ofZ5 (w2 ⟨j.val % 5, by omega⟩))) i =
      Z20.mul (sum2 fun j => Z20.mul (qMat ⟨i.val / 5, by omega⟩ j) (w1 j))
        (Z20.ofZ5 (uAction5Z5 w2 ⟨i.val % 5, by omega⟩)) := by
  unfold uAction uAction5Z5 uMat
  have hfun : (fun j : Fin 10 =>
      Z20.mul
        (Z20.mul (qMat ⟨i.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩)
          (Z20.ofZ5 (vMat ⟨i.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩)))
        (Z20.mul (w1 ⟨j.val / 5, by omega⟩) (Z20.ofZ5 (w2 ⟨j.val % 5, by omega⟩)))) =
      (fun j : Fin 10 =>
        Z20.mul
          (Z20.mul (qMat ⟨i.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩) (w1 ⟨j.val / 5, by omega⟩))
          (Z20.ofZ5 (Z5.mul (vMat ⟨i.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩) (w2 ⟨j.val % 5, by omega⟩)))) := by
    funext j
    rw [Z20.ofZ5_mul, Z20.mul_assoc, ← Z20.mul_assoc (Z20.ofZ5 _) (w1 _) (Z20.ofZ5 _)]
    rw [Z20.mul_comm (Z20.ofZ5 _) (w1 _), Z20.mul_assoc, ← Z20.mul_assoc]
  rw [hfun]
  rw [sum10_kron
    (fun q => Z20.mul (qMat ⟨i.val / 5, by omega⟩ q) (w1 q))
    (fun r => Z20.ofZ5 (Z5.mul (vMat ⟨i.val % 5, by omega⟩ r) (w2 r)))]
  rw [sum5_ofZ5]

/-- Negative control 1 (full `10x10` lift): unitary `U` (dropping conjugation) maps `(B_2)_0`
to a vector NOT aligned with ANY of the 30 vectors of the canonical `d = 10` triple
(its squared overlap with every ray `(b, c)` is at most `1/5` of alignment, never `1`!). -/
theorem unitary_uMat_breaks_d10Triple (b : Fin 3) (c : Fin 10) :
    Z20.absSq (inner10 (d10Triple b c) (uAction (d10Triple ⟨2, by decide⟩ ⟨0, by decide⟩))) ≠
      Z20.ofInt (d10NormSq b * 100) := by
  intro heq
  unfold d10Triple at heq
  have hact : uAction (fun r => Z20.mul (qBasis ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨r.val / 5, by omega⟩)
        (Z20.ofZ5 (vBasis ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨r.val % 5, by omega⟩))) =
      fun r => Z20.mul (sum2 fun j => Z20.mul (qMat ⟨r.val / 5, by omega⟩ j) (qBasis ⟨2, by decide⟩ ⟨0, by decide⟩ j))
        (Z20.ofZ5 (uAction5Z5 (vBasis ⟨2, by decide⟩ ⟨0, by decide⟩) ⟨r.val % 5, by omega⟩)) := by
    funext r; exact uAction_kron _ _ r
  change Z20.absSq (inner10
      (fun r => Z20.mul (qBasis b ⟨c.val / 5, by omega⟩ ⟨r.val / 5, by omega⟩)
        (Z20.ofZ5 (vBasis b ⟨c.val % 5, by omega⟩ ⟨r.val % 5, by omega⟩)))
      (uAction (fun r => Z20.mul (qBasis ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨r.val / 5, by omega⟩)
        (Z20.ofZ5 (vBasis ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨r.val % 5, by omega⟩))))) =
    Z20.ofInt (d10NormSq b * 100) at heq
  rw [hact] at heq
  rw [inner10_kron
    (qBasis b ⟨c.val / 5, by omega⟩)
    (fun q => sum2 fun j => Z20.mul (qMat q j) (qBasis ⟨2, by decide⟩ ⟨0, by decide⟩ j))
    (vBasis b ⟨c.val % 5, by omega⟩)
    (uAction5Z5 (vBasis ⟨2, by decide⟩ ⟨0, by decide⟩)), Z20.absSq_mul] at heq
  have hofZ5_abs : ∀ z : Z5, Z20.absSq (Z20.ofZ5 z) = Z20.ofZ5 (Z5.absSq z) := by
    intro z; simp [Z20.absSq, Z5.absSq, Z20.conj_ofZ5, Z20.ofZ5_mul]
  rw [hofZ5_abs] at heq
  have h5 := congrArg (Z20.mul (Z20.ofInt 5)) heq
  let qVal (b0 : Fin 3) (q0 : Fin 2) : Int :=
    (Z20.absSq (inner2 (qBasis b0 q0)
      (fun i => sum2 fun j => Z20.mul (qMat i j) (qBasis ⟨2, by decide⟩ ⟨0, by decide⟩ j)))).re.a0
  have hqBound : ∀ (b0 : Fin 3) (q0 : Fin 2),
      qVal b0 q0 ≤ 4 * qNormSq b0 ∧
        Z20.absSq (inner2 (qBasis b0 q0)
          (fun i => sum2 fun j => Z20.mul (qMat i j) (qBasis ⟨2, by decide⟩ ⟨0, by decide⟩ j))) =
        Z20.ofInt (qVal b0 q0) := by
    decide
  rcases hqBound b ⟨c.val / 5, by omega⟩ with ⟨hm_le, hm_eq⟩
  let m : Int := qVal b ⟨c.val / 5, by omega⟩
  change m ≤ 4 * qNormSq b at hm_le
  change _ = Z20.ofInt m at hm_eq
  rw [hm_eq] at h5
  have h5v := (unitary_vMat_breaks_q1 b ⟨c.val % 5, by omega⟩).1
  have hrearr :
      Z20.mul (Z20.ofInt 5)
        (Z20.mul (Z20.ofInt m)
          (Z20.ofZ5 (Z5.absSq (inner5Z5 (vBasis b ⟨c.val % 5, by omega⟩)
            (uAction5Z5 (vBasis ⟨2, by decide⟩ ⟨0, by decide⟩)))))) =
      Z20.mul (Z20.ofInt m)
        (Z20.ofZ5 (Z5.mul (Z5.ofInt 5)
          (Z5.absSq (inner5Z5 (vBasis b ⟨c.val % 5, by omega⟩)
            (uAction5Z5 (vBasis ⟨2, by decide⟩ ⟨0, by decide⟩)))))) := by
    change Z20.mul (Z20.ofZ5 (Z5.ofInt 5)) (Z20.mul (Z20.ofZ5 (Z5.ofInt m)) _) =
      Z20.mul (Z20.ofZ5 (Z5.ofInt m)) _
    rw [← Z20.mul_assoc, Z20.mul_comm (Z20.ofZ5 (Z5.ofInt 5)) (Z20.ofZ5 (Z5.ofInt m)),
      Z20.mul_assoc, ← Z20.ofZ5_mul]
  rw [hrearr, h5v] at h5
  have hmulInt : ∀ x y : Int, Z20.mul (Z20.ofInt x) (Z20.ofInt y) = Z20.ofInt (x * y) := by
    intro x y; simp [Z20.ofInt, Z20.ofZ5, Z20.mul, Z5.ofInt, Z5.mul, Z5.sub, Z5.add, Z5.zero]
  change Z20.mul (Z20.ofInt m) (Z20.ofInt (vNormSq b * 25)) =
    Z20.mul (Z20.ofInt 5) (Z20.ofInt (d10NormSq b * 100)) at h5
  rw [hmulInt, hmulInt] at h5
  have hint : m * (vNormSq b * 25) = 5 * (d10NormSq b * 100) := by
    simpa [Z20.ofInt, Z20.ofZ5, Z5.ofInt] using h5
  unfold d10NormSq at hint
  have hqvAll : ∀ b0 : Fin 3,
      (qNormSq b0 = 1 ∧ vNormSq b0 = 1) ∨ (qNormSq b0 = 2 ∧ vNormSq b0 = 5) := by
    decide
  rcases hqvAll b with ⟨hq, hv⟩ | ⟨hq, hv⟩ <;> (rw [hq] at hm_le hint; rw [hv] at hint; omega)

/-- Negative control 2: unitary square `tilde_U^2` is NOT scalar
(`tilde_U^2[0, 2] != 0` while `tilde_U^2[0, 0] = 0`), contrasting directly with
antiunitary `tilde_U * conj(tilde_U) = 10 * I_10`. -/
theorem unitary_uMat_sq_not_scalar :
    matMul10 uMat uMat ⟨0, by decide⟩ ⟨2, by decide⟩ ≠ Z20.zero ∧
    matMul10 uMat uMat ⟨0, by decide⟩ ⟨0, by decide⟩ = Z20.zero := by
  have hsq : ∀ i j : Fin 10,
      matMul10 uMat uMat i j =
        Z20.mul (matMul2 qMat qMat ⟨i.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩)
          (Z20.ofZ5 (matMul5Z5 vMat vMat ⟨i.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩)) := by
    intro i j
    unfold matMul10 uMat
    have hfun : (fun k : Fin 10 =>
        Z20.mul
          (Z20.mul (qMat ⟨i.val / 5, by omega⟩ ⟨k.val / 5, by omega⟩)
            (Z20.ofZ5 (vMat ⟨i.val % 5, by omega⟩ ⟨k.val % 5, by omega⟩)))
          (Z20.mul (qMat ⟨k.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩)
            (Z20.ofZ5 (vMat ⟨k.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩)))) =
        (fun k : Fin 10 =>
          Z20.mul
            (Z20.mul (qMat ⟨i.val / 5, by omega⟩ ⟨k.val / 5, by omega⟩) (qMat ⟨k.val / 5, by omega⟩ ⟨j.val / 5, by omega⟩))
            (Z20.ofZ5 (Z5.mul (vMat ⟨i.val % 5, by omega⟩ ⟨k.val % 5, by omega⟩) (vMat ⟨k.val % 5, by omega⟩ ⟨j.val % 5, by omega⟩)))) := by
      funext k
      rw [Z20.ofZ5_mul, Z20.mul_assoc, ← Z20.mul_assoc (Z20.ofZ5 _) (qMat _ _) (Z20.ofZ5 _)]
      rw [Z20.mul_comm (Z20.ofZ5 _) (qMat _ _), Z20.mul_assoc, ← Z20.mul_assoc]
    rw [hfun]
    rw [sum10_kron
      (fun q => Z20.mul (qMat ⟨i.val / 5, by omega⟩ q) (qMat q ⟨j.val / 5, by omega⟩))
      (fun r => Z20.ofZ5 (Z5.mul (vMat ⟨i.val % 5, by omega⟩ r) (vMat r ⟨j.val % 5, by omega⟩)))]
    rw [sum5_ofZ5]
    rfl
  rw [hsq ⟨0, by decide⟩ ⟨2, by decide⟩, hsq ⟨0, by decide⟩ ⟨0, by decide⟩]
  decide

/-- Typed `Terms` packaging the pinned `d = 10` Clifford census (`72,000` elements),
460-digit critical ray study, 77 bounded PSLQ searches, and explicit `OPEN` global status. -/
structure D10CliffordCensusTerms where
  cl2Order : Nat := 24
  cl5Order : Nat := 3000
  totalScanned : Nat := 72000
  nontrivialUnitaryFixers : Nat := 0
  antiunitaryFixers : Nat := 1
  antiunitaryCl2Index : Nat := 17
  antiunitaryCl5Index : Nat := 2966
  realFixedLocusDim : Nat := 10
  ambientRealDim : Nat := 20
  workingDecimalDigits : Nat := 460
  pslqBoundedSearches : Nat := 77
  globalOptimumStatus : String := "OPEN"
  authorityEffect : String := "None"
  order_product : cl2Order * cl5Order = totalScanned

/-- Pinned census instance matching `d10_clifford_census_20260728.json`. -/
def pinnedD10CensusTerms : D10CliffordCensusTerms :=
  { order_product := by decide }

/-- Refutation of the earlier trivial-stabilizer claim under the unitary-plus-antiunitary
Clifford census, while preserving exact honesty that unitary-only fixers equal `0` and
global optimality over `CP^9` remains `"OPEN"`. -/
theorem trivial_stabilizer_refuted_when_antiunitary_included (t : D10CliffordCensusTerms)
    (hUnitaryZero : t.nontrivialUnitaryFixers = 0)
    (hAntiOne : t.antiunitaryFixers = 1)
    (hOpen : t.globalOptimumStatus = "OPEN") :
    t.nontrivialUnitaryFixers + t.antiunitaryFixers = 1 ∧
    t.nontrivialUnitaryFixers + t.antiunitaryFixers ≠ 0 ∧
    t.nontrivialUnitaryFixers = 0 ∧
    t.globalOptimumStatus = "OPEN" := by
  refine ⟨by omega, by omega, hUnitaryZero, hOpen⟩

theorem pinned_d10_census_refutes_trivial_stabilizer :
    pinnedD10CensusTerms.nontrivialUnitaryFixers + pinnedD10CensusTerms.antiunitaryFixers = 1 ∧
    pinnedD10CensusTerms.nontrivialUnitaryFixers = 0 ∧
    pinnedD10CensusTerms.realFixedLocusDim = 10 ∧
    pinnedD10CensusTerms.ambientRealDim = 20 ∧
    pinnedD10CensusTerms.globalOptimumStatus = "OPEN" ∧
    pinnedD10CensusTerms.authorityEffect = "None" := by
  decide

end MUB.DimensionTenStabilizer

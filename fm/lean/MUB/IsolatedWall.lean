import Std

/-!
Exact algebraic wall equivalences over `Q(sqrt(6))` and concrete mixed-state
density-operator counterexample `rho = (I_2 / 2) tensor (e e^*)` for the
canonical isolated MUB triple `T_0 = {Z_2 tensor Z_3, X_2 tensor Q_0, Y_2 tensor Q_1}`
in dimension `d = 6`.

Core Lean 4.33.0 only (zero Mathlib, zero `sorry`, zero custom declarations).
-/
namespace MUB.IsolatedWall

-- ============================================================================
-- Section A: Exact quadratic field Q(sqrt(6)) and affine wall equivalences
-- ============================================================================

/-- Exact element `a + b * sqrt(6)` of `Q(sqrt(6))`. -/
structure QSqrt6 where
  a : Rat
  b : Rat
  deriving DecidableEq, Repr

namespace QSqrt6

def fromRat (q : Rat) : QSqrt6 := ⟨q, 0⟩
def add (x y : QSqrt6) : QSqrt6 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : QSqrt6) : QSqrt6 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : QSqrt6) : QSqrt6 := ⟨-x.a, -x.b⟩
def mul (x y : QSqrt6) : QSqrt6 := ⟨x.a * y.a + 6 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def scale (q : Rat) (x : QSqrt6) : QSqrt6 := ⟨q * x.a, q * x.b⟩

/-- Exact strict positivity predicate for `a + b * sqrt(6) > 0` under `sqrt(6) > 0`. -/
def Pos (x : QSqrt6) : Prop :=
  (0 < x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ 0 < x.b) ∨
  (0 < x.a ∧ x.b < 0 ∧ 6 * x.b * x.b < x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a < 6 * x.b * x.b)

def lt (x y : QSqrt6) : Prop := (y.sub x).Pos

end QSqrt6

/-- Pure-state isolated feasibility wall `W = (88 + 3 sqrt(6)) / 100`. -/
def wallScore : QSqrt6 := ⟨88 / 100, 3 / 100⟩

/-- Pure-state isolated two-copy agreement floor `C_* = (24 - sqrt(6)) / 120`. -/
def matchFloor : QSqrt6 := ⟨24 / 120, -1 / 120⟩

/-- Pure-state isolated gap constant `c = (4 - sqrt(6)) / 40`. -/
def gapConst : QSqrt6 := ⟨4 / 40, -1 / 40⟩

/-- Affine feasibility transform `f = (8 - 18 C) / 5`. -/
def wallFromAgreement (c : QSqrt6) : QSqrt6 :=
  ((QSqrt6.fromRat 8).sub (c.scale 18)).scale (1 / 5)

/-- Inverse affine agreement transform `C = (8 - 5 f) / 18`. -/
def agreementFromWall (w : QSqrt6) : QSqrt6 :=
  ((QSqrt6.fromRat 8).sub (w.scale 5)).scale (1 / 18)

theorem wall_iff_agreement (c w : QSqrt6) :
    wallFromAgreement c = w ↔ c = agreementFromWall w := by
  cases c with
  | mk ca cb =>
    cases w with
    | mk wa wb =>
      simp only [wallFromAgreement, agreementFromWall, QSqrt6.fromRat, QSqrt6.sub, QSqrt6.scale,
        QSqrt6.mk.injEq]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> grind

theorem isolated_wall_from_match_floor :
    wallFromAgreement matchFloor = wallScore := by
  simp only [wallFromAgreement, QSqrt6.fromRat, QSqrt6.sub, QSqrt6.scale, matchFloor, wallScore,
    QSqrt6.mk.injEq]
  grind

theorem isolated_match_floor_from_wall :
    agreementFromWall wallScore = matchFloor := by
  simp only [agreementFromWall, QSqrt6.fromRat, QSqrt6.sub, QSqrt6.scale, matchFloor, wallScore,
    QSqrt6.mk.injEq]
  grind

theorem isolated_gap_from_wall :
    ((QSqrt6.fromRat 1).sub wallScore).scale (5 / 6) = gapConst := by
  simp only [QSqrt6.fromRat, QSqrt6.sub, QSqrt6.scale, wallScore, gapConst, QSqrt6.mk.injEq]
  grind

def sqSum (xs : List Rat) : Rat :=
  (xs.map (fun x => x * x)).sum

def devSqSum (xs : List Rat) : Rat :=
  (xs.map (fun x => (x - 1 / 6) * (x - 1 / 6))).sum

theorem devSqSum_eq (xs : List Rat) :
    devSqSum xs = sqSum xs - (1 / 3 : Rat) * xs.sum + (xs.length : Rat) / 36 := by
  induction xs with
  | nil => simp [devSqSum, sqSum]; grind
  | cons x xs ih =>
    simp [devSqSum, sqSum, List.map_cons, List.sum_cons] at *
    grind

/-- Exact affine identity linking feasibility `f = 1 - (6/5) sum_{b,j} (p_{b,j} - 1/6)^2`
to mean two-copy agreement `C = (1/3) sum_{b,j} p_{b,j}^2` for any three normalized
6-outcome probability distributions. -/
theorem feasibility_eq_wall_of_agreement
    (p0 p1 p2 : List Rat)
    (hl0 : p0.length = 6) (hl1 : p1.length = 6) (hl2 : p2.length = 6)
    (hs0 : p0.sum = 1) (hs1 : p1.sum = 1) (hs2 : p2.sum = 1) :
    (1 : Rat) - (6 / 5 : Rat) * (devSqSum p0 + devSqSum p1 + devSqSum p2) =
      (8 - 18 * ((sqSum p0 + sqSum p1 + sqSum p2) / 3)) / 5 := by
  have h0 := devSqSum_eq p0
  have h1 := devSqSum_eq p1
  have h2 := devSqSum_eq p2
  rw [hl0, hs0] at h0
  rw [hl1, hs1] at h1
  rw [hl2, hs2] at h2
  grind

theorem mixed_one_sixth_lt_match_floor :
    QSqrt6.lt (QSqrt6.fromRat (1 / 6)) matchFloor := by
  right; right; left
  simp [QSqrt6.sub, QSqrt6.fromRat, matchFloor]
  grind

theorem match_floor_lt_upper_endpoint :
    QSqrt6.lt matchFloor (QSqrt6.fromRat (4 / 9)) := by
  left
  simp [QSqrt6.sub, QSqrt6.fromRat, matchFloor]
  grind

theorem wall_score_lt_one :
    QSqrt6.lt wallScore (QSqrt6.fromRat 1) := by
  right; right; left
  simp [QSqrt6.sub, QSqrt6.fromRat, wallScore]
  grind

/-- Inhabited rational-bracket separation for `sqrt(6)`: any positive rational enclosure
`lo <= sqrt(6) <= hi < 4` places `(24 - hi)/120` strictly above `1/6`. -/
theorem sqrt6_interval_separation
    (lo hi : Rat)
    (hlo : 0 < lo) (hhi : 0 < hi)
    (hlo2 : lo * lo ≤ 6) (hhi2 : 6 ≤ hi * hi) (hhi4 : hi < 4) :
    (1 / 6 : Rat) < (24 - hi) / 120 ∧ (24 - hi) / 120 ≤ (24 - lo) / 120 := by
  have hle : lo ≤ hi := by
    by_cases h : lo ≤ hi
    · exact h
    · have hgt : hi < lo := by grind
      have hpos : 0 < (lo - hi) * (lo + hi) := by
        have hnn : 0 ≤ (lo - hi) * (lo + hi) :=
          Rat.mul_nonneg (by grind) (by grind)
        have hne : (lo - hi) * (lo + hi) ≠ 0 := by
          intro hzero
          have h1 : lo - hi ≠ 0 := by grind
          have h2 : lo + hi ≠ 0 := by grind
          have hinv := congrArg (fun x => x * (lo - hi)⁻¹) hzero
          grind
        grind
      grind
  grind

theorem sqrt6_concrete_bracket :
    (0 : Rat) < 244 / 100 ∧ (0 : Rat) < 245 / 100 ∧
    (244 / 100 : Rat) * (244 / 100) ≤ 6 ∧
    (6 : Rat) ≤ (245 / 100 : Rat) * (245 / 100) ∧
    (245 / 100 : Rat) < 4 := by grind

-- ============================================================================
-- Section B: Concrete ring R3 = Z[sqrt(3)] and C3 = Z[sqrt(3), i] for T_0 & rho
-- ============================================================================

/-- Exact integer element `re + s3 * sqrt(3)` in `Z[sqrt(3)]`. -/
structure R3 where
  re : Int
  s3 : Int
  deriving DecidableEq, Repr

namespace R3

def zero : R3 := ⟨0, 0⟩
def one : R3 := ⟨1, 0⟩
def ofInt (n : Int) : R3 := ⟨n, 0⟩
def add (x y : R3) : R3 := ⟨x.re + y.re, x.s3 + y.s3⟩
def sub (x y : R3) : R3 := ⟨x.re - y.re, x.s3 - y.s3⟩
def neg (x : R3) : R3 := ⟨-x.re, -x.s3⟩
def mul (x y : R3) : R3 := ⟨x.re * y.re + 3 * x.s3 * y.s3, x.re * y.s3 + x.s3 * y.re⟩

/-- Cone of elements `a + b * sqrt(3)` that are nonnegative under BOTH real embeddings
(`a >= 0` and `a^2 >= 3 b^2`). Every square in `R3` and every sum of squares lies here. -/
def StrongNonneg (x : R3) : Prop :=
  0 ≤ x.re ∧ 3 * x.s3 * x.s3 ≤ x.re * x.re

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hprod : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    grind

theorem sq_strong_nonneg (x : R3) : StrongNonneg (mul x x) := by
  cases x with
  | mk a b =>
    constructor
    · simp only [mul]
      have ha : 0 ≤ a * a := int_mul_self_nonneg a
      have hb : 0 ≤ b * b := int_mul_self_nonneg b
      have h3b : 0 ≤ 3 * (b * b) := Int.mul_nonneg (by omega) hb
      grind
    · simp only [mul]
      have hsq : 0 ≤ (a * a - 3 * b * b) * (a * a - 3 * b * b) := int_mul_self_nonneg _
      grind

theorem strong_nonneg_add {x y : R3} (hx : StrongNonneg x) (hy : StrongNonneg y) :
    StrongNonneg (add x y) := by
  cases x with
  | mk a1 b1 =>
    cases y with
    | mk a2 b2 =>
      simp only [StrongNonneg] at hx hy
      rcases hx with ⟨ha1, hsq1⟩
      rcases hy with ⟨ha2, hsq2⟩
      constructor
      · simp only [add]; omega
      · simp only [add]
        have hcross : 3 * b1 * b2 ≤ a1 * a2 := by
          by_cases hneg : 3 * b1 * b2 ≤ 0
          · have ha : 0 ≤ a1 * a2 := Int.mul_nonneg ha1 ha2
            omega
          · have hpos : 0 < 3 * b1 * b2 := by omega
            have ha : 0 ≤ a1 * a2 := Int.mul_nonneg ha1 ha2
            have hb1 : 0 ≤ b1 * b1 := int_mul_self_nonneg b1
            have hb2 : 0 ≤ b2 * b2 := int_mul_self_nonneg b2
            have h1 : 0 ≤ 3 * b1 * b1 := by
              have : 0 ≤ 3 * (b1 * b1) := Int.mul_nonneg (by omega) hb1
              grind
            have h2 : 0 ≤ 3 * b2 * b2 := by
              have : 0 ≤ 3 * (b2 * b2) := Int.mul_nonneg (by omega) hb2
              grind
            have hmul1 : (3 * b1 * b1) * (3 * b2 * b2) ≤ (a1 * a1) * (3 * b2 * b2) :=
              Int.mul_le_mul_of_nonneg_right hsq1 h2
            have hmul2 : (a1 * a1) * (3 * b2 * b2) ≤ (a1 * a1) * (a2 * a2) :=
              Int.mul_le_mul_of_nonneg_left hsq2 (int_mul_self_nonneg a1)
            have hsq_le : (3 * b1 * b2) * (3 * b1 * b2) ≤ (a1 * a2) * (a1 * a2) := by
              have htrans : (3 * b1 * b1) * (3 * b2 * b2) ≤ (a1 * a1) * (a2 * a2) :=
                Int.le_trans hmul1 hmul2
              grind
            by_cases hlt : a1 * a2 < 3 * b1 * b2
            · have hsum_pos : 0 < a1 * a2 + 3 * b1 * b2 := by omega
              have hdiff_pos : 0 < 3 * b1 * b2 - a1 * a2 := by omega
              have hprod_pos : 0 < (3 * b1 * b2 - a1 * a2) * (a1 * a2 + 3 * b1 * b2) :=
                Int.mul_pos hdiff_pos hsum_pos
              grind
            · omega
        grind

theorem add_comm (x y : R3) : add x y = add y x := by
  cases x; cases y; simp [add]; grind

theorem add_assoc (x y z : R3) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp [add]; grind

theorem mul_comm (x y : R3) : mul x y = mul y x := by
  cases x; cases y; simp [mul]; grind

end R3

/-- Exact element `re + i * im` in `Z[sqrt(3), i]`. -/
structure C3 where
  re : R3
  im : R3
  deriving DecidableEq, Repr

namespace C3

def zero : C3 := ⟨R3.zero, R3.zero⟩
def one : C3 := ⟨R3.one, R3.zero⟩
def scalar (n : Int) : C3 := ⟨R3.ofInt n, R3.zero⟩
def add (x y : C3) : C3 := ⟨R3.add x.re y.re, R3.add x.im y.im⟩
def sub (x y : C3) : C3 := ⟨R3.sub x.re y.re, R3.sub x.im y.im⟩
def neg (x : C3) : C3 := ⟨R3.neg x.re, R3.neg x.im⟩
def conj (x : C3) : C3 := ⟨x.re, R3.neg x.im⟩
def mulI (x : C3) : C3 := ⟨R3.neg x.im, x.re⟩
def mul (x y : C3) : C3 :=
  ⟨R3.sub (R3.mul x.re y.re) (R3.mul x.im y.im),
   R3.add (R3.mul x.re y.im) (R3.mul x.im y.re)⟩

def normSq (z : C3) : R3 :=
  R3.add (R3.mul z.re z.re) (R3.mul z.im z.im)

theorem normSq_strong_nonneg (z : C3) : R3.StrongNonneg (normSq z) :=
  R3.strong_nonneg_add (R3.sq_strong_nonneg z.re) (R3.sq_strong_nonneg z.im)

theorem conj_mul_self (z : C3) : mul (conj z) z = ⟨normSq z, R3.zero⟩ := by
  cases z with
  | mk r i =>
    cases r; cases i
    simp [mul, conj, normSq, R3.add, R3.sub, R3.neg, R3.mul, R3.zero]
    grind

theorem add_zero (x : C3) : add x zero = x := by
  cases x with
  | mk r i => cases r; cases i; simp [add, zero, R3.add, R3.zero]

theorem zero_add (x : C3) : add zero x = x := by
  cases x with
  | mk r i => cases r; cases i; simp [add, zero, R3.add, R3.zero]

theorem add_comm (x y : C3) : add x y = add y x := by
  cases x with
  | mk xr xi => cases y with
    | mk yr yi => cases xr; cases xi; cases yr; cases yi; simp [add, R3.add]; grind

theorem add_assoc (x y z : C3) : add (add x y) z = add x (add y z) := by
  cases x with
  | mk xr xi => cases y with
    | mk yr yi => cases z with
      | mk zr zi =>
        cases xr; cases xi; cases yr; cases yi; cases zr; cases zi
        simp [add, R3.add]; grind

theorem mul_comm (x y : C3) : mul x y = mul y x := by
  cases x with
  | mk xr xi => cases y with
    | mk yr yi =>
      cases xr; cases xi; cases yr; cases yi
      simp [mul, R3.add, R3.sub, R3.mul]; grind

theorem mul_assoc (x y z : C3) : mul (mul x y) z = mul x (mul y z) := by
  cases x with
  | mk xr xi => cases y with
    | mk yr yi => cases z with
      | mk zr zi =>
        cases xr; cases xi; cases yr; cases yi; cases zr; cases zi
        simp [mul, R3.add, R3.sub, R3.mul]; grind

theorem left_distrib (x y z : C3) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with
  | mk xr xi => cases y with
    | mk yr yi => cases z with
      | mk zr zi =>
        cases xr; cases xi; cases yr; cases yi; cases zr; cases zi
        simp [mul, add, R3.add, R3.sub, R3.mul]; grind

theorem right_distrib (x y z : C3) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem conj_add (x y : C3) : conj (add x y) = add (conj x) (conj y) := by
  cases x with
  | mk xr xi => cases y with
    | mk yr yi =>
      cases xr; cases xi; cases yr; cases yi
      simp [conj, add, R3.add, R3.neg]; grind

theorem conj_mul (x y : C3) : conj (mul x y) = mul (conj x) (conj y) := by
  cases x with
  | mk xr xi => cases y with
    | mk yr yi =>
      cases xr; cases xi; cases yr; cases yi
      simp [conj, mul, R3.add, R3.sub, R3.neg, R3.mul]; grind

end C3

/-- Exact `2 * omega^n` in `C3 = Z[sqrt(3), i]`, where `omega = (-1 + i * sqrt(3)) / 2`. -/
def twicePhase (n : Int) : C3 :=
  match n.emod 3 with
  | 0 => C3.scalar 2
  | 1 => ⟨⟨-1, 0⟩, ⟨0, 1⟩⟩
  | _ => ⟨⟨-1, 0⟩, ⟨0, -1⟩⟩

/-- Canonical isolated triple `T_0` scaled into `C3`:
Basis 0 (`Z_2 tensor Z_3`) has `lengthSq = 1`; Bases 1 (`X_2 tensor Q_0`) and
2 (`Y_2 tensor Q_1`) are scaled by `2 * sqrt(6)` so `lengthSq = 24`. -/
def t0LengthSq (b : Fin 3) : Int :=
  if b.val = 0 then 1 else 24

def t0Entry (b : Fin 3) (c row : Fin 6) : C3 :=
  let j2 : Int := row.val / 3
  let j3 : Int := row.val % 3
  let m2 : Int := c.val / 3
  let m3 : Int := c.val % 3
  match b.val with
  | 0 => if c = row then C3.one else C3.zero
  | 1 =>
    let ph := twicePhase (j3 * m3)
    if (j2 * m2) % 2 = 1 then C3.neg ph else ph
  | _ =>
    let ph := twicePhase (j3 * j3 + m3 * j3)
    if j2 = 0 then ph
    else if m2 = 0 then C3.mulI ph
    else C3.neg (C3.mulI ph)

def sum6 (f : Fin 6 → C3) : C3 :=
  C3.add (C3.add (C3.add (f 0) (f 1)) (C3.add (f 2) (f 3))) (C3.add (f 4) (f 5))

def innerC3 (u v : Fin 6 → C3) : C3 :=
  sum6 (fun i => C3.mul (C3.conj (u i)) (v i))

def quadForm (m : Fin 6 → Fin 6 → C3) (v : Fin 6 → C3) : C3 :=
  sum6 (fun p => sum6 (fun q => C3.mul (C3.mul (C3.conj (v p)) (m p q)) (v q)))

def traceC3 (m : Fin 6 → Fin 6 → C3) : C3 :=
  sum6 (fun i => m i i)

def traceSqC3 (m : Fin 6 → Fin 6 → C3) : C3 :=
  sum6 (fun i => sum6 (fun j => C3.mul (m i j) (m j i)))

/-- Mixed state `12 * rho` where `rho = (I_2 / 2) tensor (e e^*)` with `e = Q_2[:, 0]`. -/
def rhoScaled (p q : Fin 6) : C3 :=
  if p.val / 3 = q.val / 3 then
    let r : Int := p.val % 3
    let c : Int := q.val % 3
    twicePhase (2 * r * r - 2 * c * c)
  else
    C3.zero

/-- Unnormalized rank-1 factors `u_0, u_1` with `24 * rho = 2 * rhoScaled = u_0 u_0^* + u_1 u_1^*`. -/
def rhoFactor0 (p : Fin 6) : C3 :=
  if p.val < 3 then
    let r : Int := p.val % 3
    twicePhase (2 * r * r)
  else C3.zero

def rhoFactor1 (p : Fin 6) : C3 :=
  if p.val ≥ 3 then
    let r : Int := p.val % 3
    twicePhase (2 * r * r)
  else C3.zero

def twiceRho (p q : Fin 6) : C3 :=
  C3.mul (C3.scalar 2) (rhoScaled p q)

theorem t0_within_basis_gram (b : Fin 3) (c e : Fin 6) :
    innerC3 (t0Entry b c) (t0Entry b e) =
      if c = e then C3.scalar (t0LengthSq b) else C3.zero := by
  decide +revert

theorem t0_between_basis_mub (b d : Fin 3) (c e : Fin 6) (h : b.val < d.val) :
    R3.mul (R3.ofInt 6) (C3.normSq (innerC3 (t0Entry b c) (t0Entry d e))) =
      R3.ofInt (t0LengthSq b * t0LengthSq d) := by
  decide +revert

theorem rho_hermitian (p q : Fin 6) :
    rhoScaled p q = C3.conj (rhoScaled q p) := by
  decide +revert

theorem rho_trace_scaled :
    traceC3 rhoScaled = C3.scalar 12 := by
  decide

theorem rho_sq_trace_scaled :
    traceSqC3 rhoScaled = C3.scalar 72 := by
  decide

theorem rho_psd_outer_factorization (p q : Fin 6) :
    twiceRho p q =
      C3.add (C3.mul (rhoFactor0 p) (C3.conj (rhoFactor0 q)))
             (C3.mul (rhoFactor1 p) (C3.conj (rhoFactor1 q))) := by
  decide +revert

private theorem sum6_add (f g : Fin 6 → C3) :
    sum6 (fun i => C3.add (f i) (g i)) = C3.add (sum6 f) (sum6 g) := by
  simp only [sum6, C3.add, R3.add, C3.mk.injEq, R3.mk.injEq]
  constructor <;> constructor <;> omega

private theorem sum6_left_mul (c : C3) (f : Fin 6 → C3) :
    C3.mul c (sum6 f) = sum6 (fun i => C3.mul c (f i)) := by
  simp only [sum6, C3.left_distrib]

private theorem sum6_right_mul (f : Fin 6 → C3) (c : C3) :
    C3.mul (sum6 f) c = sum6 (fun i => C3.mul (f i) c) := by
  simp only [sum6, C3.right_distrib]

private theorem sum6_conj (f : Fin 6 → C3) :
    C3.conj (sum6 f) = sum6 (fun i => C3.conj (f i)) := by
  simp only [sum6, C3.conj_add]

theorem quadForm_outer (u v : Fin 6 → C3) :
    quadForm (fun p q => C3.mul (u p) (C3.conj (u q))) v =
      ⟨C3.normSq (innerC3 u v), R3.zero⟩ := by
  have hfactor :
      quadForm (fun p q => C3.mul (u p) (C3.conj (u q))) v =
        C3.mul (C3.conj (innerC3 u v)) (innerC3 u v) := by
    unfold quadForm innerC3
    rw [sum6_conj, sum6_right_mul]
    congr 1
    funext p
    rw [sum6_left_mul]
    congr 1
    funext q
    rw [C3.conj_mul]
    have hcc : C3.conj (C3.conj (u p)) = u p := by
      cases u p with
      | mk r i => cases r; cases i; simp [C3.conj, R3.neg]
    dsimp only
    rw [hcc, C3.mul_comm (u p) (C3.conj (v p)), C3.mul_assoc (C3.conj (v p)), C3.mul_assoc (u p), ← C3.mul_assoc]
  rw [hfactor, C3.conj_mul_self]

theorem quadForm_add (m1 m2 : Fin 6 → Fin 6 → C3) (v : Fin 6 → C3) :
    quadForm (fun p q => C3.add (m1 p q) (m2 p q)) v =
      C3.add (quadForm m1 v) (quadForm m2 v) := by
  unfold quadForm
  rw [← sum6_add]
  congr 1
  funext p
  rw [← sum6_add]
  congr 1
  funext q
  rw [C3.left_distrib, C3.right_distrib]

/-- Universal positive-semidefiniteness of `24 * rho` over `C3`: for EVERY vector `v : Fin 6 -> C3`,
the Hermitian quadratic form `v^* (24 * rho) v` is real (`im = 0`) and lies in the strongly
nonnegative cone `R3.StrongNonneg`. -/
theorem rho_psd_for_all_vectors (v : Fin 6 → C3) :
    (quadForm twiceRho v).im = R3.zero ∧ R3.StrongNonneg (quadForm twiceRho v).re := by
  have hmat : twiceRho = fun p q =>
      C3.add (C3.mul (rhoFactor0 p) (C3.conj (rhoFactor0 q)))
             (C3.mul (rhoFactor1 p) (C3.conj (rhoFactor1 q))) := by
    funext p q
    exact rho_psd_outer_factorization p q
  rw [hmat, quadForm_add, quadForm_outer, quadForm_outer]
  constructor
  · simp [C3.add, R3.add, R3.zero]
  · exact R3.strong_nonneg_add
      (C3.normSq_strong_nonneg (innerC3 rhoFactor0 v))
      (C3.normSq_strong_nonneg (innerC3 rhoFactor1 v))

/-- Exact uniform `1/6` overlaps on all 18 canonical `T_0` measurement vectors:
`w_{b,c}^* (12 * rho) w_{b,c} = 2 * ||w_{b,c}||^2`, so `p_{b,c}(rho) = 2 / 12 = 1 / 6`. -/
theorem rho_t0_overlaps_one_sixth (b : Fin 3) (c : Fin 6) :
    quadForm rhoScaled (t0Entry b c) = C3.scalar (2 * t0LengthSq b) := by
  decide +revert

theorem rho_two_copy_agreement_one_sixth :
    (1 / 3 : Rat) * (18 * ((1 / 6 : Rat) * (1 / 6))) = 1 / 6 := by
  grind

-- Negative control: replacing Q_2[:, 0] with Q_0[:, 0] = (1, 1, 1)/sqrt(3) breaks uniformity.
def rhoBadScaled (p q : Fin 6) : C3 :=
  if p.val / 3 = q.val / 3 then C3.scalar 2 else C3.zero

theorem rho_q0_breaks_uniformity :
    quadForm rhoBadScaled (t0Entry 1 0) = C3.scalar (6 * t0LengthSq 1) ∧
      (6 : Int) ≠ 2 := by
  decide

end MUB.IsolatedWall

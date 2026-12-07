/-
Provenance: fm/lean/Math/OmegaCodex/
  Bridge.lean, Presentation.lean, ReadoutDescent.lean, Recovery.lean.
Local git blobs match the GitHub main contents blobs
  eac48c2019d4f23d3020575aadbdf6ca82134a24,
  3e4afc16c1dff78163649e828711eafb749c77e5,
  facff9e7acd2a156bd0dbd0a418e939317d27f3f,
  3c0cbdfb8e8af78a63429d5ea276b41fac114e65.
Init only. AuthorityEffect: None.
The source imports OmegaCodex.Core, OmegaCodex.Presentation, and WitnessedDifference.
Those imports are not copied. Statements that need them stay in the source.
-/
/-!
# OmegaCodex finite excerpt

Integer bit clause, the pair type `a + b√2`, readout descent on `Fin N`,
and the written lookup-price inequality.
Lean 4.33.0. The Math lake project is not built here.
-/

namespace OmegaCodexSheet

/-! ## Bit clause -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
    exact hp

theorem sq_sum_le_twice (a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h := int_sq_nonneg (a - b)
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    have hsub : a - b = a + -b := Int.sub_eq_add_neg
    rw [hsub, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_neg]
    omega
  omega

/-- `(e00 + e10)² + (e01 - e11)² ≤ 4`. -/
def BitClause (e00 e01 e10 e11 : Int) : Prop :=
  (e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4

instance (e00 e01 e10 e11 : Int) : Decidable (BitClause e00 e01 e10 e11) :=
  inferInstanceAs (Decidable ((e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4))

theorem chsh_sq_le_eight_of_bitClause (e00 e01 e10 e11 : Int)
    (h : BitClause e00 e01 e10 e11) :
    (e00 + e01 + e10 - e11) * (e00 + e01 + e10 - e11) ≤ 8 := by
  have hs := sq_sum_le_twice (e00 + e10) (e01 - e11)
  have heq : e00 + e01 + e10 - e11 = (e00 + e10) + (e01 - e11) := by omega
  rw [heq]
  unfold BitClause at h
  omega

theorem counting_table_violates_bitClause : ¬ BitClause 1 1 1 (-1) := by decide

theorem all_agree_table_meets_bitClause : BitClause 1 1 1 1 := by decide

theorem counting_table_capacity_eight :
    ((1 + 1) * (1 + 1) + (1 - (-1)) * (1 - (-1)) : Int) = 8 ∧
      (1 + 1 + 1 - (-1) : Int) = 4 := by
  decide

/-! ## Pair type `a + b√2` -/

structure Rt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def rt2zero : Rt2 := ⟨0, 0⟩
def rt2one : Rt2 := ⟨1, 0⟩
def sqrt2 : Rt2 := ⟨0, 1⟩
def rt2add (x y : Rt2) : Rt2 := ⟨x.a + y.a, x.b + y.b⟩
def rt2sub (x y : Rt2) : Rt2 := ⟨x.a - y.a, x.b - y.b⟩
def rt2mul (x y : Rt2) : Rt2 := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩
def rt2conj (x : Rt2) : Rt2 := ⟨x.a, - x.b⟩
def rt2double (x : Rt2) : Rt2 := ⟨2 * x.a, 2 * x.b⟩

def rt2pos (x : Rt2) : Prop :=
  (0 < x.a ∧ (0 ≤ x.b ∨ 2 * (x.b * x.b) < x.a * x.a)) ∨
  (0 < x.b ∧ (0 ≤ x.a ∨ x.a * x.a < 2 * (x.b * x.b)))

instance (x : Rt2) : Decidable (rt2pos x) :=
  inferInstanceAs (Decidable ((0 < x.a ∧ (0 ≤ x.b ∨ 2 * (x.b * x.b) < x.a * x.a)) ∨
    (0 < x.b ∧ (0 ≤ x.a ∨ x.a * x.a < 2 * (x.b * x.b)))))

def rt2lt (x y : Rt2) : Prop := rt2pos (rt2sub y x)

instance (x y : Rt2) : Decidable (rt2lt x y) :=
  inferInstanceAs (Decidable (rt2pos (rt2sub y x)))

theorem sqrt2_squares_to_two : rt2mul sqrt2 sqrt2 = ⟨2, 0⟩ := by decide

theorem conj_involutive (x : Rt2) : rt2conj (rt2conj x) = x := by
  cases x
  simp only [rt2conj, Int.neg_neg]

theorem sqrt2_times (x : Rt2) : rt2mul sqrt2 x = ⟨2 * x.b, x.a⟩ := by
  cases x with
  | mk p q =>
    simp only [rt2mul, sqrt2, Rt2.mk.injEq]
    constructor <;> omega

theorem rt2double_add (x y : Rt2) :
    rt2add (rt2double x) (rt2double y) = rt2double (rt2add x y) := by
  cases x
  cases y
  simp only [rt2add, rt2double, Rt2.mk.injEq]
  constructor <;> omega

def gQuad (x : Rt2) : Rt2 := rt2mul x x
def gConj (x : Rt2) : Rt2 := rt2mul (rt2conj x) (rt2conj x)
def gMid2 (x : Rt2) : Rt2 := rt2add (gQuad x) (gConj x)

def cmpPlus (x y : Rt2) : Rt2 := rt2mul sqrt2 (rt2add x y)
def cmpMinus (x y : Rt2) : Rt2 := rt2mul sqrt2 (rt2sub x y)

theorem quartic_rival_not_conserved :
    (3 * 3 + 4 * 4 + 0 * 0 : Int) = 25 ∧
    (3 * 3 * (3 * 3) + 4 * 4 * (4 * 4) + 0 * 0 * (0 * 0) : Int) = 337 ∧
    rt2add (gQuad ⟨0, 7⟩) (gQuad ⟨0, -1⟩) = ⟨100, 0⟩ ∧
    rt2add (gQuad (gQuad ⟨0, 7⟩)) (gQuad (gQuad ⟨0, -1⟩)) = ⟨9608, 0⟩ ∧
    (25 * (10 * 10) : Int) = 100 * (5 * 5) ∧
    (337 * (10 * 10 * (10 * 10)) : Int) ≠ 9608 * (5 * 5 * (5 * 5)) ∧
    (337 * 4 : Int) = 1348 ∧ (9608 : Int) = 2402 * 4 := by
  decide

def c1 : Rt2 := ⟨-3, -8⟩
def c2 : Rt2 := ⟨12, -2⟩

theorem conjugate_state_divergence :
    gQuad c1 = ⟨137, 48⟩ ∧ gQuad c2 = ⟨152, -48⟩ ∧
    gConj c1 = ⟨137, -48⟩ ∧ gConj c2 = ⟨152, 48⟩ ∧
    rt2add (gQuad c1) (gQuad c2) = ⟨289, 0⟩ ∧ rt2add (gConj c1) (gConj c2) = ⟨289, 0⟩ ∧
    gConj c1 ≠ gQuad c1 ∧
    gMid2 c1 = ⟨274, 0⟩ ∧ gMid2 c2 = ⟨304, 0⟩ ∧ rt2add (gMid2 c1) (gMid2 c2) = ⟨578, 0⟩ ∧
    gMid2 ⟨1, 1⟩ = ⟨6, 0⟩ ∧ gMid2 ⟨3, 2⟩ = ⟨34, 0⟩ ∧ (6 * 6 : Int) ≠ 2 * 34 := by
  decide

theorem conjugate_readout_reverses_order :
    rt2pos ⟨-1, 1⟩ ∧ rt2lt ⟨-1, 1⟩ ⟨1, 0⟩ ∧
    gConj ⟨-1, 1⟩ = ⟨3, 2⟩ ∧ gConj ⟨1, 0⟩ = ⟨1, 0⟩ ∧ rt2lt ⟨1, 0⟩ ⟨3, 2⟩ ∧
    gMid2 ⟨-1, 1⟩ = ⟨6, 0⟩ ∧ rt2lt ⟨2, 0⟩ ⟨6, 0⟩ := by
  decide

theorem cross_identity (x y z w : Int) :
    (x + y) * (z + w) + (x - y) * (z - w) = 2 * (x * z + y * w) := by
  have h1 : (x + y) * (z + w) = x * z + x * w + y * z + y * w := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (x - y) * (z - w) = x * z - x * w - y * z + y * w := by
    have hx : x - y = x + -y := Int.sub_eq_add_neg
    have hz : z - w = z + -w := Int.sub_eq_add_neg
    rw [hx, hz, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_neg]
    omega
  omega

theorem polarization_identity (p q : Int) :
    (p + q) * (p + q) - (p + -q) * (p + -q) = 4 * (p * q) := by
  have h1 : (p + q) * (p + q) = p * p + p * q + q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (p + -q) * (p + -q) = p * p - p * q - q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg,
      Int.neg_mul, Int.neg_neg]
    omega
  have h3 : q * p = p * q := Int.mul_comm q p
  omega

theorem sum_sq_identity (p q : Int) :
    (p + q) * (p + q) + (p + -q) * (p + -q) = 2 * (p * p + q * q) := by
  have h1 : (p + q) * (p + q) = p * p + p * q + q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (p + -q) * (p + -q) = p * p - p * q - q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg,
      Int.neg_mul, Int.neg_neg]
    omega
  omega

theorem two_sq (q : Int) : (2 * q) * (2 * q) = 4 * (q * q) := by
  have h22 : (2 * 2 : Int) = 4 := by decide
  calc
    (2 * q) * (2 * q) = 2 * (q * (2 * q)) := by rw [Int.mul_assoc]
    _ = 2 * (2 * (q * q)) := by rw [Int.mul_left_comm q 2 q]
    _ = (2 * 2) * (q * q) := by rw [← Int.mul_assoc]
    _ = 4 * (q * q) := by rw [h22]

theorem quadratic_readout_sqrt2_homogeneous (x : Rt2) :
    gQuad (rt2mul sqrt2 x) = rt2double (gQuad x) := by
  rw [sqrt2_times]
  cases x with
  | mk p q =>
    simp only [gQuad, rt2mul, rt2double, Rt2.mk.injEq]
    constructor
    · rw [two_sq q]
      have h4 : (4 : Int) = 2 * 2 := by decide
      calc
        4 * (q * q) + 2 * (p * p) = 2 * (p * p) + 4 * (q * q) := by rw [Int.add_comm]
        _ = 2 * (p * p) + 2 * (2 * (q * q)) := by rw [h4, Int.mul_assoc]
        _ = 2 * (p * p + 2 * (q * q)) := by rw [← Int.mul_add]
    · have h1 : (2 * q) * p = 2 * (q * p) := Int.mul_assoc 2 q p
      have h2 : p * (2 * q) = 2 * (p * q) := by
        calc
          p * (2 * q) = (p * 2) * q := by rw [← Int.mul_assoc]
          _ = (2 * p) * q := by rw [Int.mul_comm p 2]
          _ = 2 * (p * q) := by rw [Int.mul_assoc]
      calc
        (2 * q) * p + p * (2 * q) = 2 * (q * p) + 2 * (p * q) := by rw [h1, h2]
        _ = 2 * (q * p + p * q) := by rw [← Int.mul_add]
        _ = 2 * (p * q + q * p) := by rw [Int.add_comm (q * p) (p * q)]

theorem sq_expand (x y : Int) :
    (x + y) * (x + y) = x * x + x * y + y * x + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

theorem sq_sub_expand (x y : Int) :
    (x - y) * (x - y) = x * x - x * y - y * x + y * y := by
  rw [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg]
  omega

theorem mul_expand (x y z w : Int) :
    (x + y) * (z + w) = x * z + x * w + y * z + y * w := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

theorem mul_sub_expand (x y z w : Int) :
    (x - y) * (z - w) = x * z - x * w - y * z + y * w := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_add,
    Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  omega

theorem distribute4 (t u v w : Int) :
    2 * (t + u + v + w) = 2 * t + 2 * u + 2 * v + 2 * w := by
  rw [Int.mul_add, Int.mul_add, Int.mul_add]

theorem sub_square_sum (x y : Int) :
    x * x - x * y - y * x + y * y = x * x + -(x * y) + -(y * x) + y * y := by
  omega

/-- Re-checked from the integer expansions above. The source calls
`WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity`. -/
theorem quadratic_readout_conserves (x y : Rt2) :
    rt2add (gQuad (rt2add x y)) (gQuad (rt2sub x y)) =
      rt2double (rt2add (gQuad x) (gQuad y)) := by
  cases x with
  | mk p q =>
    cases y with
    | mk r s =>
      simp only [gQuad, rt2mul, rt2add, rt2sub, rt2double, Rt2.mk.injEq]
      constructor
      · rw [sq_expand p r, sq_expand q s, sq_sub_expand p r, sq_sub_expand q s,
          sub_square_sum p r, sub_square_sum q s, distribute4, distribute4]
        omega
      · rw [mul_expand p r q s, mul_expand q s p r, mul_sub_expand p r q s, mul_sub_expand q s p r]
        omega

theorem quadratic_readout_conserves_normalized (x y : Rt2) :
    rt2add (gQuad (cmpPlus x y)) (gQuad (cmpMinus x y)) =
      rt2double (rt2double (rt2add (gQuad x) (gQuad y))) := by
  unfold cmpPlus cmpMinus
  rw [quadratic_readout_sqrt2_homogeneous, quadratic_readout_sqrt2_homogeneous,
    rt2double_add, quadratic_readout_conserves]

def Sqrt2Homogeneous (g : Rt2 → Rt2) : Prop := ∀ x, g (rt2mul sqrt2 x) = rt2double (g x)

theorem quadratic_readout_is_sqrt2_homogeneous : Sqrt2Homogeneous gQuad :=
  quadratic_readout_sqrt2_homogeneous

theorem rt2mul_comm (x y : Rt2) : rt2mul x y = rt2mul y x := by
  cases x
  cases y
  simp only [rt2mul, Rt2.mk.injEq, Int.mul_comm]
  constructor <;> first | trivial | omega

theorem rt2conj_mul (x y : Rt2) : rt2conj (rt2mul x y) = rt2mul (rt2conj x) (rt2conj y) := by
  cases x
  cases y
  simp only [rt2mul, rt2conj, Rt2.mk.injEq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  constructor <;> first | trivial | omega

theorem rt2mul_assoc (x y z : Rt2) : rt2mul (rt2mul x y) z = rt2mul x (rt2mul y z) := by
  cases x
  cases y
  cases z
  simp only [rt2mul, Rt2.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  constructor <;> first | trivial | omega

theorem gConj_mul (x y : Rt2) : gConj (rt2mul x y) = rt2mul (gConj x) (gConj y) := by
  unfold gConj
  rw [rt2conj_mul]
  rw [rt2mul_assoc, ← rt2mul_assoc (rt2conj y), rt2mul_comm (rt2conj y) (rt2conj x),
    rt2mul_assoc, ← rt2mul_assoc]

theorem gMid_not_multiplicative :
    rt2mul ⟨1, 1⟩ ⟨1, 1⟩ = ⟨3, 2⟩ ∧
      rt2double (gMid2 (rt2mul ⟨1, 1⟩ ⟨1, 1⟩)) ≠ rt2mul (gMid2 ⟨1, 1⟩) (gMid2 ⟨1, 1⟩) := by
  decide

theorem no_integer_scalar_squares_to_two : ¬ ∃ s : Int, s * s = 2 := by
  rintro ⟨s, hs⟩
  have hmul : (s * s).natAbs = s.natAbs * s.natAbs := Int.natAbs_mul s s
  rw [hs] at hmul
  have h2 : (2 : Int).natAbs = 2 := by decide
  rw [h2] at hmul
  match h0 : s.natAbs with
  | 0 => simp [h0] at hmul
  | 1 => simp [h0] at hmul
  | n + 2 =>
    have hle : 2 ≤ s.natAbs := by omega
    have hsq : 4 ≤ s.natAbs * s.natAbs := Nat.mul_le_mul hle hle
    omega

theorem shared_part_has_no_integer_normalizer : ¬ ∃ s : Int, s * s * 2 = 1 := by
  rintro ⟨s, hs⟩
  omega

/-! ## Readout descent

Equal reports force equal readouts. Same shape as the quotient decoder.
The new content is the remainder fixtures. -/

universe u v w

def Descends {X : Type u} {Q : Type v} {R : Type w} (q : X → Q) (r : X → R) : Prop :=
  ∀ x y : X, q x = q y → r x = r y

theorem descends_of_factor {X : Type u} {Q : Type v} {R : Type w}
    (q : X → Q) (r : X → R) (rbar : Q → R)
    (h : ∀ x, r x = rbar (q x)) : Descends q r := by
  intro x y hxy
  rw [h x, h y, hxy]

theorem not_descends_of_pair {X : Type u} {Q : Type v} {R : Type w}
    (q : X → Q) (r : X → R) (x y : X)
    (hq : q x = q y) (hr : r x ≠ r y) : ¬ Descends q r :=
  fun h => hr (h x y hq)

theorem factor_of_descends {X : Type u} {Q : Type v} {R : Type w}
    (q : X → Q) (r : X → R) (s : Q → X)
    (hs : ∀ a, q (s a) = a) (h : Descends q r) : ∀ x, r x = r (s (q x)) := by
  intro x
  exact h x (s (q x)) (hs (q x)).symm

theorem descends_iff_factor {X : Type u} {Q : Type v} {R : Type w}
    (q : X → Q) (r : X → R) (s : Q → X)
    (hs : ∀ a, q (s a) = a) : Descends q r ↔ ∃ rbar : Q → R, ∀ x, r x = rbar (q x) :=
  ⟨fun h => ⟨fun a => r (s a), factor_of_descends q r s hs h⟩,
   fun ⟨rbar, hf⟩ => descends_of_factor q r rbar hf⟩

def modRead (N k : Nat) (x : Fin N) : Nat := x.val % k

theorem mod_descends_of_dvd (N m d : Nat) (hdm : d ∣ m) :
    Descends (modRead N m) (modRead N d) := by
  intro x y hxy
  unfold modRead at *
  rw [← Nat.mod_mod_of_dvd x.val hdm, ← Nat.mod_mod_of_dvd y.val hdm, hxy]

theorem lt_of_dvd_of_not_dvd {N m d : Nat} (hN : 0 < N) (hm : m ∣ N) (hd : d ∣ N)
    (h : ¬ d ∣ m) : m < N := by
  have hle : m ≤ N := Nat.le_of_dvd hN hm
  cases Nat.lt_or_ge m N with
  | inl hlt => exact hlt
  | inr hge =>
    have : m = N := Nat.le_antisymm hle hge
    subst this
    exact absurd hd h

theorem mod_not_descends (N m d : Nat) (hmN : m < N) (h : ¬ d ∣ m) :
    ¬ Descends (modRead N m) (modRead N d) := by
  apply not_descends_of_pair (modRead N m) (modRead N d) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hmN⟩
    ⟨m, hmN⟩
  · simp [modRead]
  · intro heq
    apply h
    simp [modRead] at heq
    exact Nat.dvd_of_mod_eq_zero heq.symm

theorem mod_descends_iff (N m d : Nat) (hN : 0 < N) (hm : m ∣ N) (hd : d ∣ N) :
    Descends (modRead N m) (modRead N d) ↔ d ∣ m := by
  constructor
  · intro h
    by_cases hdm : d ∣ m
    · exact hdm
    · exact absurd h (mod_not_descends N m d (lt_of_dvd_of_not_dvd hN hm hd hdm) hdm)
  · exact mod_descends_of_dvd N m d

theorem mod_descends_iff_general (N m d : Nat) :
    Descends (modRead N m) (modRead N d) ↔ d ∣ m ∨ N ≤ m := by
  constructor
  · intro h
    by_cases hdm : d ∣ m
    · exact Or.inl hdm
    · cases Nat.lt_or_ge m N with
      | inl hlt => exact absurd h (mod_not_descends N m d hlt hdm)
      | inr hge => exact Or.inr hge
  · intro h
    cases h with
    | inl hdm => exact mod_descends_of_dvd N m d hdm
    | inr hle =>
      intro x y hxy
      unfold modRead at *
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hle),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hle)] at hxy
      rw [hxy]

theorem mod_descends_without_dvd_N :
    Descends (modRead 4 4) (modRead 4 3) ∧ ¬ (3 ∣ 4) := by
  refine ⟨?_, by decide⟩
  intro x y hxy
  have hx := Nat.mod_eq_of_lt x.isLt
  have hy := Nat.mod_eq_of_lt y.isLt
  unfold modRead at *
  rw [hx, hy] at hxy
  rw [hxy]

theorem fixture_twelve_four_two : Descends (modRead 12 4) (modRead 12 2) :=
  mod_descends_of_dvd 12 4 2 ⟨2, rfl⟩

theorem fixture_twelve_four_three :
    modRead 12 4 ⟨0, by decide⟩ = modRead 12 4 ⟨4, by decide⟩ ∧
    modRead 12 3 ⟨0, by decide⟩ ≠ modRead 12 3 ⟨4, by decide⟩ ∧
    ¬ Descends (modRead 12 4) (modRead 12 3) :=
  ⟨by decide, by decide, mod_not_descends 12 4 3 (by decide) (by decide)⟩

/-! ## Written price

`rounds n m = n * m - 1` and the inequality on that expression.
This is not an instrumented lookup count. -/

def rounds (n m : Nat) : Nat := n * m - 1

theorem rounds_lt_of_pos (n m : Nat) (h : 0 < n * m) : rounds n m < n * m := by
  unfold rounds
  omega

theorem rounds_two_three : rounds 2 3 = 5 ∧ rounds 2 3 < 2 * 3 := by decide

def lookupBudget (n m c : Nat) : Nat := rounds n m * (n * m * (1 + c))

theorem price_arith (a c : Nat) : a + (a - 1) * (a * (1 + c)) ≤ a * (a * (1 + c)) := by
  cases a with
  | zero => simp
  | succ a' =>
    have hb : a' + 1 ≤ (a' + 1) * (1 + c) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_sub_cancel, Nat.succ_mul a' ((a' + 1) * (1 + c))]
    omega

theorem price_written (n m c : Nat) :
    n * m + lookupBudget n m c ≤ n * m * (n * m * (1 + c)) := by
  unfold lookupBudget rounds
  exact price_arith (n * m) c

end OmegaCodexSheet

#print axioms OmegaCodexSheet.int_sq_nonneg
#print axioms OmegaCodexSheet.sq_sum_le_twice
#print axioms OmegaCodexSheet.chsh_sq_le_eight_of_bitClause
#print axioms OmegaCodexSheet.counting_table_violates_bitClause
#print axioms OmegaCodexSheet.all_agree_table_meets_bitClause
#print axioms OmegaCodexSheet.counting_table_capacity_eight
#print axioms OmegaCodexSheet.sqrt2_squares_to_two
#print axioms OmegaCodexSheet.conj_involutive
#print axioms OmegaCodexSheet.sqrt2_times
#print axioms OmegaCodexSheet.rt2double_add
#print axioms OmegaCodexSheet.quartic_rival_not_conserved
#print axioms OmegaCodexSheet.conjugate_state_divergence
#print axioms OmegaCodexSheet.conjugate_readout_reverses_order
#print axioms OmegaCodexSheet.sq_expand
#print axioms OmegaCodexSheet.sq_sub_expand
#print axioms OmegaCodexSheet.mul_expand
#print axioms OmegaCodexSheet.mul_sub_expand
#print axioms OmegaCodexSheet.distribute4
#print axioms OmegaCodexSheet.sub_square_sum
#print axioms OmegaCodexSheet.cross_identity
#print axioms OmegaCodexSheet.polarization_identity
#print axioms OmegaCodexSheet.sum_sq_identity
#print axioms OmegaCodexSheet.two_sq
#print axioms OmegaCodexSheet.quadratic_readout_sqrt2_homogeneous
#print axioms OmegaCodexSheet.quadratic_readout_conserves
#print axioms OmegaCodexSheet.quadratic_readout_conserves_normalized
#print axioms OmegaCodexSheet.quadratic_readout_is_sqrt2_homogeneous
#print axioms OmegaCodexSheet.rt2mul_comm
#print axioms OmegaCodexSheet.rt2conj_mul
#print axioms OmegaCodexSheet.rt2mul_assoc
#print axioms OmegaCodexSheet.gConj_mul
#print axioms OmegaCodexSheet.gMid_not_multiplicative
#print axioms OmegaCodexSheet.no_integer_scalar_squares_to_two
#print axioms OmegaCodexSheet.shared_part_has_no_integer_normalizer
#print axioms OmegaCodexSheet.descends_of_factor
#print axioms OmegaCodexSheet.not_descends_of_pair
#print axioms OmegaCodexSheet.factor_of_descends
#print axioms OmegaCodexSheet.descends_iff_factor
#print axioms OmegaCodexSheet.mod_descends_of_dvd
#print axioms OmegaCodexSheet.lt_of_dvd_of_not_dvd
#print axioms OmegaCodexSheet.mod_not_descends
#print axioms OmegaCodexSheet.mod_descends_iff
#print axioms OmegaCodexSheet.mod_descends_iff_general
#print axioms OmegaCodexSheet.mod_descends_without_dvd_N
#print axioms OmegaCodexSheet.fixture_twelve_four_two
#print axioms OmegaCodexSheet.fixture_twelve_four_three
#print axioms OmegaCodexSheet.rounds_lt_of_pos
#print axioms OmegaCodexSheet.rounds_two_three
#print axioms OmegaCodexSheet.price_arith
#print axioms OmegaCodexSheet.price_written

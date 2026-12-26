import Aleph.«0.4.1.14.0.Undischarged»

/-!
# Finite claims from paper 050

Diagonal and integer forms of the vector and quantum observer claims
whose Aleph types were missing. Hermitian, CPTP, and Hahn-Banach
carriers stay outside this file. A proved row is a theorem. A standard,
interpretive, or packaging row is an undischarged name.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

def iabs (a : Int) : Int := if 0 ≤ a then a else -a

theorem iabs_nonneg (a : Int) : 0 ≤ iabs a := by
  unfold iabs
  split <;> omega

theorem sq_nonneg_here (g : Int) : 0 ≤ g * g := by
  rcases Int.le_total 0 g with hg | hg
  · exact Int.mul_nonneg hg hg
  · have h' : 0 ≤ -g := by omega
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

theorem iabs_eq_natAbs (a : Int) : iabs a = (a.natAbs : Int) := by
  cases a with
  | ofNat n =>
      have hn : 0 ≤ (n : Int) := Int.natCast_nonneg _
      simp [iabs, hn, Int.natAbs]
  | negSucc n =>
      simp [iabs, Int.natAbs]

theorem iabs_mul (x y : Int) : iabs (x * y) = iabs x * iabs y := by
  rw [iabs_eq_natAbs, iabs_eq_natAbs x, iabs_eq_natAbs y, Int.natAbs_mul]
  simp

/-- Repair does not change cycle circulation, and the integer
coordinate reading 2 is not the squared reading. -/
theorem po050_a1 (a b c p q r : Int) :
    ((b - a) - (q - p)) + ((c - b) - (r - q)) + ((a - c) - (p - r))
        = (b - a) + (c - b) + (a - c) ∧
      ((1 : Int) + 1 = 2 ∧ 2 * 2 ≠ 2) := by
  constructor
  · omega
  · decide

/-- Half trace distance on a diagonal integer entry. -/
def halfTrace (x : Int) : Rat := (iabs x : Rat) / 2

/-- Quantum branch: the gauge is the half-trace gauge. -/
structure QuantumBranch where
  gauge : Int → Rat
  helstromGauge : gauge = halfTrace

theorem halfTrace_antitone {x y : Int} (h : iabs x ≤ iabs y) :
    halfTrace x ≤ halfTrace y := by
  unfold halfTrace
  have hc : (iabs x : Rat) ≤ (iabs y : Rat) := by exact_mod_cast h
  grind

/-- Conditional selection on the diagonal: absolute homogeneity
and the unit value `1/2` force the half-trace gauge.
Shared by A4 and QM-081-C3. -/
theorem po050_a4 (j : Int → Rat)
    (hhom : ∀ c x, j (c * x) = (c.natAbs : Rat) * j x)
    (hj : j 1 = (1 : Rat) / 2) (n : Int) :
    j n = (n.natAbs : Rat) / 2 := by
  have h := hhom n 1
  rw [Int.mul_one] at h
  rw [h, hj]
  grind

def dot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def l1 : List Int → Int
  | [] => 0
  | x :: xs => iabs x + l1 xs

def sgn (a : Int) : Int := if 0 ≤ a then 1 else -1

def sgns : List Int → List Int
  | [] => []
  | x :: xs => sgn x :: sgns xs

theorem sgn_mul (a : Int) : sgn a * a = iabs a := by
  unfold sgn iabs
  split <;> omega

theorem l1_nonneg : ∀ ω : List Int, 0 ≤ l1 ω
  | [] => by simp [l1]
  | x :: xs => by
      simp [l1]
      exact Int.add_nonneg (iabs_nonneg x) (l1_nonneg xs)

theorem dual_attain (ω : List Int) : dot (sgns ω) ω = l1 ω := by
  induction ω with
  | nil => simp [dot, l1, sgns]
  | cons x xs ih =>
      simp [dot, l1, sgns, sgn_mul, ih]

theorem one_of_iabs (φ : Int) (h : iabs φ ≤ 1) : φ = -1 ∨ φ = 0 ∨ φ = 1 := by
  unfold iabs at h
  by_cases hp : 0 ≤ φ
  · have : φ ≤ 1 := by simpa [hp] using h
    omega
  · have : -φ ≤ 1 := by simpa [hp] using h
    omega

theorem mul_le_iabs (φ ω : Int) (h : iabs φ ≤ 1) : φ * ω ≤ iabs ω := by
  rcases one_of_iabs φ h with h1 | h0 | hp
  · subst h1
    unfold iabs
    split <;> omega
  · subst h0
    unfold iabs
    split <;> omega
  · subst hp
    unfold iabs
    split <;> omega

theorem dual_upper (φ ω : List Int) (h : ∀ a, a ∈ φ → iabs a ≤ 1) :
    dot φ ω ≤ l1 ω := by
  induction ω generalizing φ with
  | nil => simp [dot, l1]
  | cons y ys ih =>
      cases φ with
      | nil =>
          simp [dot, l1]
          exact Int.add_nonneg (iabs_nonneg y) (l1_nonneg ys)
      | cons a as =>
          have ha : iabs a ≤ 1 := h a (by simp)
          have htail : ∀ b, b ∈ as → iabs b ≤ 1 :=
            fun b hb => h b (List.mem_cons_of_mem a hb)
          have h1 := mul_le_iabs a y ha
          have h2 := ih as htail
          simp [dot, l1]
          omega

theorem rat_pow_two (a : Rat) : a ^ 2 = a * a := by
  rw [Rat.pow_succ, Rat.pow_one]

theorem rat_two_pos : (0 : Rat) < 2 := by
  rw [← Rat.natCast_ofNat (a := 2), Rat.natCast_pos]
  decide

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -a := by
      simpa [Rat.neg_zero] using Rat.neg_le_neg h
    rw [show a * a = (-a) * (-a) by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]]
    exact Rat.mul_nonneg hneg hneg

theorem rat_pow_two_nonneg (a : Rat) : 0 ≤ a ^ 2 := by
  rw [rat_pow_two]
  exact rat_sq_nonneg a

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hleft := (Rat.add_le_add_right (a := a) (b := b) (c := c)).mpr h1
  have hright := (Rat.add_le_add_left (a := c) (b := d) (c := b)).mpr h2
  exact Rat.le_trans hleft hright

theorem rat_le_add_of_nonneg_left {p q : Rat} (hp : 0 ≤ p) : q ≤ p + q := by
  have h := (Rat.add_le_add_right (a := 0) (b := p) (c := q)).mpr hp
  simpa [Rat.zero_add] using h

theorem rat_mul_sub (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem rat_sub_mul (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

theorem rat_sub_sq (p q : Rat) :
    (p - q) * (p - q) = p * p - p * q - q * p + q * q := by
  have hstep : (p * p - p * q) - (q * p - q * q) =
      p * p - p * q - q * p + q * q := by
    rw [Rat.sub_eq_add_neg (p * p) (p * q), Rat.sub_eq_add_neg (q * p) (q * q),
      Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc,
      ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
  calc
    (p - q) * (p - q) = p * (p - q) - q * (p - q) := rat_mul_sub p q (p - q)
    _ = (p * p - p * q) - (q * p - q * q) := by rw [rat_sub_mul, rat_sub_mul]
    _ = p * p - p * q - q * p + q * q := hstep

theorem rat_add_sq (r s : Rat) :
    (r + s) * (r + s) = r * r + r * s + s * r + s * s := by
  calc
    (r + s) * (r + s) = r * (r + s) + s * (r + s) := Rat.add_mul r s (r + s)
    _ = (r * r + r * s) + (s * r + s * s) := by rw [Rat.mul_add, Rat.mul_add]
    _ = r * r + r * s + s * r + s * s := by rw [← Rat.add_assoc]

theorem cross_same (a b x y : Rat) :
    (a * y) * (b * x) = (a * x) * (b * y) := by
  calc
    (a * y) * (b * x) = a * y * b * x := by rw [← Rat.mul_assoc (a * y) b x]
    _ = a * (y * b) * x := by rw [Rat.mul_assoc a y b]
    _ = a * (b * y) * x := by rw [Rat.mul_comm y b]
    _ = a * b * y * x := by rw [← Rat.mul_assoc a b y]
    _ = a * b * (y * x) := by rw [Rat.mul_assoc (a * b) y x]
    _ = a * b * (x * y) := by rw [Rat.mul_comm y x]
    _ = a * b * x * y := by rw [← Rat.mul_assoc (a * b) x y]
    _ = a * (b * x) * y := by rw [Rat.mul_assoc a b x]
    _ = a * (x * b) * y := by rw [Rat.mul_comm b x]
    _ = a * x * b * y := by rw [← Rat.mul_assoc a x b]
    _ = (a * x) * (b * y) := by rw [Rat.mul_assoc (a * x) b y]

theorem sq_mul (u v : Rat) : (u * v) * (u * v) = (u * u) * (v * v) := by
  calc
    (u * v) * (u * v) = u * v * u * v := by rw [← Rat.mul_assoc (u * v) u v]
    _ = u * (v * u) * v := by rw [Rat.mul_assoc u v u]
    _ = u * (u * v) * v := by rw [Rat.mul_comm v u]
    _ = u * u * v * v := by rw [← Rat.mul_assoc u u v]
    _ = (u * u) * (v * v) := by rw [Rat.mul_assoc (u * u) v v]

theorem cancel_cross (c : Rat) : -c + -c + c + c = 0 := by
  calc
    -c + -c + c + c = (-c + -c) + (c + c) := by rw [Rat.add_assoc]
    _ = -(c + c) + (c + c) := by rw [← Rat.neg_add]
    _ = 0 := Rat.neg_add_cancel _

theorem expand_norm_sq (p q r s : Rat) (hc : p * q = r * s) :
    (p - q) * (p - q) + (r + s) * (r + s) = p * p + q * q + r * r + s * s := by
  have hq : q * p = p * q := Rat.mul_comm q p
  have hs : s * r = r * s := Rat.mul_comm s r
  have hcross : -(p * q) + -(q * p) + r * s + s * r = 0 := by
    rw [hq, hs, hc]
    exact cancel_cross (r * s)
  calc
    (p - q) * (p - q) + (r + s) * (r + s)
        = (p * p - p * q - q * p + q * q) + (r * r + r * s + s * r + s * s) := by
          rw [rat_sub_sq, rat_add_sq]
    _ = p * p + q * q + r * r + s * s + (-(p * q) + -(q * p) + r * s + s * r) := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
          ac_rfl
    _ = p * p + q * q + r * r + s * s + 0 := by rw [hcross]
    _ = p * p + q * q + r * r + s * s := by rw [Rat.add_zero]

theorem cs_expand (a b x y : Rat) :
    (a * y - b * x) * (a * y - b * x) + (a * x + b * y) * (a * x + b * y) =
      (a * a + b * b) * (x * x + y * y) := by
  have hc : (a * y) * (b * x) = (a * x) * (b * y) := cross_same a b x y
  have hexpand :=
    expand_norm_sq (a * y) (b * x) (a * x) (b * y) hc
  have hdist :
      (a * a) * (x * x) + (a * a) * (y * y) + (b * b) * (x * x) + (b * b) * (y * y) =
        (a * a + b * b) * (x * x + y * y) := by
    calc
      (a * a) * (x * x) + (a * a) * (y * y) + (b * b) * (x * x) + (b * b) * (y * y)
          = (a * a) * (x * x) + ((a * a) * (y * y) + ((b * b) * (x * x) + (b * b) * (y * y))) := by
            rw [Rat.add_assoc, Rat.add_assoc]
      _ = (a * a) * (x * x) + ((b * b) * (x * x) + ((a * a) * (y * y) + (b * b) * (y * y))) := by
            rw [Rat.add_left_comm ((a * a) * (y * y)) ((b * b) * (x * x))]
      _ = ((a * a) * (x * x) + (b * b) * (x * x)) +
            ((a * a) * (y * y) + (b * b) * (y * y)) := by
            rw [← Rat.add_assoc, ← Rat.add_assoc]
      _ = (a * a + b * b) * (x * x) + (a * a + b * b) * (y * y) := by
            rw [← Rat.add_mul, ← Rat.add_mul]
      _ = (a * a + b * b) * (x * x + y * y) := by
            rw [← Rat.mul_add]
  have hterms :
      (a * y) * (a * y) + (b * x) * (b * x) + (a * x) * (a * x) + (b * y) * (b * y) =
        (a * a) * (y * y) + (b * b) * (x * x) + (a * a) * (x * x) + (b * b) * (y * y) := by
    rw [sq_mul a y, sq_mul b x, sq_mul a x, sq_mul b y]
  calc
    (a * y - b * x) * (a * y - b * x) + (a * x + b * y) * (a * x + b * y)
        = (a * y) * (a * y) + (b * x) * (b * x) + (a * x) * (a * x) + (b * y) * (b * y) :=
          hexpand
    _ = (a * a) * (y * y) + (b * b) * (x * x) + (a * a) * (x * x) + (b * b) * (y * y) := hterms
    _ = (a * a + b * b) * (x * x + y * y) := by
          have hreorder :
              (a * a) * (y * y) + (b * b) * (x * x) + (a * a) * (x * x) + (b * b) * (y * y) =
                (a * a) * (x * x) + (a * a) * (y * y) + (b * b) * (x * x) + (b * b) * (y * y) := by
            ac_rfl
          rw [hreorder, hdist]

theorem cs_rat (a b x y : Rat) :
    (a * x + b * y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
  rw [rat_pow_two, rat_pow_two a, rat_pow_two b, rat_pow_two x, rat_pow_two y]
  have hid := cs_expand a b x y
  have hsq : 0 ≤ (a * y - b * x) * (a * y - b * x) := rat_sq_nonneg _
  have hle : (a * x + b * y) * (a * x + b * y) ≤
      (a * y - b * x) * (a * y - b * x) + (a * x + b * y) * (a * x + b * y) :=
    rat_le_add_of_nonneg_left hsq
  exact Rat.le_trans hle (by rw [hid]; exact Rat.le_refl)

theorem two_mul_half : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel 2 (Rat.ne_of_gt rat_two_pos)]

theorem rat_ofNat_prod (a b : Nat) :
    (a : Rat) * (b : Rat) = ((a * b : Nat) : Rat) :=
  (Rat.natCast_mul a b).symm

theorem add_div_same (a b c : Rat) : a / c + b / c = (a + b) / c := by
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.div_def]

theorem pythag_345 :
    ((3 : Rat) / 5) * 3 + ((4 : Rat) / 5) * 4 = 5 ∧
      ((3 : Rat) / 5) ^ 2 + ((4 : Rat) / 5) ^ 2 = 1 ∧
        (3 : Rat) ^ 2 + (4 : Rat) ^ 2 = (5 : Rat) ^ 2 := by
  have h5 : (5 : Rat) ≠ 0 := Rat.ne_of_gt (by
    rw [← Rat.natCast_ofNat (a := 5), Rat.natCast_pos]
    decide)
  have h25 : (25 : Rat) ≠ 0 := Rat.ne_of_gt (by
    rw [← Rat.natCast_ofNat (a := 25), Rat.natCast_pos]
    decide)
  have n33 : (3 : Nat) * 3 = 9 := by decide
  have n44 : (4 : Nat) * 4 = 16 := by decide
  have n55 : (5 : Nat) * 5 = 25 := by decide
  have n916 : (9 : Nat) + 16 = 25 := by decide
  have mul33 : (3 : Rat) * 3 = 9 := by
    rw [← Rat.natCast_ofNat (a := 3), rat_ofNat_prod, n33]
    exact Rat.natCast_ofNat (a := 9)
  have mul44 : (4 : Rat) * 4 = 16 := by
    rw [← Rat.natCast_ofNat (a := 4), rat_ofNat_prod, n44]
    exact Rat.natCast_ofNat (a := 16)
  have mul55 : (5 : Rat) * 5 = 25 := by
    rw [← Rat.natCast_ofNat (a := 5), rat_ofNat_prod, n55]
    exact Rat.natCast_ofNat (a := 25)
  have add916 : (9 : Rat) + 16 = 25 := by
    rw [← Rat.natCast_ofNat (a := 9), ← Rat.natCast_ofNat (a := 16), ← Rat.natCast_add, n916]
    exact Rat.natCast_ofNat (a := 25)
  have h9 : (3 : Rat) / 5 * 3 = 9 / 5 := by
    rw [Rat.mul_comm, Rat.div_def, ← Rat.mul_assoc, mul33, ← Rat.div_def]
  have h16 : (4 : Rat) / 5 * 4 = 16 / 5 := by
    rw [Rat.mul_comm, Rat.div_def, ← Rat.mul_assoc, mul44, ← Rat.div_def]
  have hsum : (9 : Rat) / 5 + 16 / 5 = 5 := by
    rw [add_div_same, add916, Rat.div_def, ← mul55, Rat.mul_assoc,
      Rat.mul_inv_cancel 5 h5, Rat.mul_one]
  have sq35 : ((3 : Rat) / 5) ^ 2 = 9 / 25 := by
    rw [rat_pow_two, Rat.div_def, sq_mul, mul33, ← Rat.inv_mul_rev, mul55, ← Rat.div_def]
  have sq45 : ((4 : Rat) / 5) ^ 2 = 16 / 25 := by
    rw [rat_pow_two, Rat.div_def, sq_mul, mul44, ← Rat.inv_mul_rev, mul55, ← Rat.div_def]
  have hunit : (9 : Rat) / 25 + 16 / 25 = 1 := by
    rw [add_div_same, add916, Rat.div_def, Rat.mul_inv_cancel 25 h25]
  have hsq : (3 : Rat) ^ 2 + (4 : Rat) ^ 2 = (5 : Rat) ^ 2 := by
    rw [← Rat.natCast_ofNat (a := 3), ← Rat.natCast_ofNat (a := 4), ← Rat.natCast_ofNat (a := 5),
      ← Rat.natCast_pow, ← Rat.natCast_pow, ← Rat.natCast_pow, ← Rat.natCast_add]
  refine ⟨?_, ?_, hsq⟩
  · rw [h9, h16, hsum]
  · calc
      ((3 : Rat) / 5) ^ 2 + ((4 : Rat) / 5) ^ 2 = 9 / 25 + ((4 : Rat) / 5) ^ 2 :=
        congrArg (fun t => t + ((4 : Rat) / 5) ^ 2) sq35
      _ = 9 / 25 + 16 / 25 := congrArg (fun t => 9 / 25 + t) sq45
      _ = 1 := hunit

/-- One-dimensional closure bound `Γ ≤ ‖d₁‖ Φ` for `Φ = |h|`. -/
theorem po050_b5 (d1 h : Int) : iabs (d1 * h) ≤ iabs d1 * iabs h := by
  rw [iabs_mul]
  omega

def rsign (a : Rat) : Rat :=
  if a < 0 then -1 else if a = 0 then 0 else 1

/-- Trace of `diag(φ,-φ)` against `diag(a,-a)`. -/
def trDiag (φ a : Rat) : Rat :=
  φ * a + (-φ) * (-a)

theorem rat_double (a : Rat) : a + a = 2 * a := by
  have h11 : (1 : Rat) + 1 = 2 := by
    rw [← Rat.natCast_ofNat (a := 1), ← Rat.natCast_add]
    have hsum : (OfNat.ofNat 1 + OfNat.ofNat (1 : Nat)) = 2 := by decide
    rw [hsum, Rat.natCast_ofNat]
  calc
    a + a = 1 * a + 1 * a := by rw [Rat.one_mul]
    _ = (1 + 1) * a := (Rat.add_mul 1 1 a).symm
    _ = 2 * a := by rw [h11]

theorem trDiag_eq (φ a : Rat) : trDiag φ a = 2 * φ * a := by
  unfold trDiag
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, rat_double, ← Rat.mul_assoc]

def sumAbsDiag : List Rat → Rat
  | [] => 0
  | a :: as => Rat.abs a + sumAbsDiag as

def sumTrDiag : List Rat → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | p :: ps, a :: as => trDiag p a + sumTrDiag ps as

def helstromWitness : List Rat → List Rat
  | [] => []
  | a :: as => ((1 : Rat) / 2) * rsign a :: helstromWitness as

theorem rsign_abs (a : Rat) : rsign a * a = Rat.abs a := by
  unfold rsign
  by_cases hlt : a < 0
  · have hle : a ≤ 0 := Rat.le_of_lt hlt
    simp [hlt, Rat.abs_of_nonpos hle, Rat.neg_mul, Rat.one_mul]
  · by_cases hz : a = 0
    · simp [hz, Rat.abs_zero]
    · have hle : 0 ≤ a := (Rat.not_lt (a := a) (b := 0)).mp hlt
      simp [hlt, hz, Rat.abs_of_nonneg hle, Rat.one_mul]

theorem abs_split (φ : Rat) (hφ : Rat.abs φ ≤ 1 / 2) : -(1 / 2) ≤ φ ∧ φ ≤ 1 / 2 := by
  have hle : φ ≤ Rat.abs φ := by
    rcases Rat.le_total (a := 0) (b := φ) with h | h
    · rw [Rat.abs_of_nonneg h]
      exact Rat.le_refl
    · rw [Rat.abs_of_nonpos h]
      exact Rat.le_trans h (by simpa [Rat.neg_zero] using Rat.neg_le_neg h)
  have hge : -Rat.abs φ ≤ φ := by
    rcases Rat.le_total (a := 0) (b := φ) with h | h
    · rw [Rat.abs_of_nonneg h]
      exact Rat.le_trans (by simpa [Rat.neg_zero] using Rat.neg_le_neg h) h
    · rw [Rat.abs_of_nonpos h, Rat.neg_neg]
      exact Rat.le_refl
  exact ⟨Rat.le_trans (Rat.neg_le_neg hφ) hge, Rat.le_trans hle hφ⟩

theorem trDiag_le (φ a : Rat) (hφ : Rat.abs φ ≤ 1 / 2) : trDiag φ a ≤ Rat.abs a := by
  rw [trDiag_eq]
  obtain ⟨hlo, hhi⟩ := abs_split φ hφ
  rcases Rat.le_total (a := 0) (b := a) with ha | ha
  · rw [Rat.abs_of_nonneg ha]
    have h2 : (2 : Rat) * φ ≤ 2 * (1 / 2) :=
      Rat.mul_le_mul_of_nonneg_left hhi (Rat.le_of_lt rat_two_pos)
    rw [two_mul_half] at h2
    have hmul : (2 * φ) * a ≤ 1 * a := Rat.mul_le_mul_of_nonneg_right h2 ha
    simpa [Rat.mul_assoc, Rat.one_mul] using hmul
  · rw [Rat.abs_of_nonpos ha]
    have h2 : (2 : Rat) * (-(1 / 2)) ≤ 2 * φ :=
      Rat.mul_le_mul_of_nonneg_left hlo (Rat.le_of_lt rat_two_pos)
    have hm : (2 : Rat) * (-(1 / 2)) = -1 := by
      rw [Rat.mul_neg, two_mul_half]
    rw [hm] at h2
    have hsum : 0 ≤ 2 * φ + 1 := by
      have h := (Rat.add_le_add_right (a := -1) (b := 2 * φ) (c := 1)).mpr h2
      simpa [Rat.neg_add_cancel, Rat.zero_add] using h
    have ha' : 0 ≤ -a := by simpa [Rat.neg_zero] using Rat.neg_le_neg ha
    have hnonneg : 0 ≤ (-a) * (2 * φ + 1) := Rat.mul_nonneg ha' hsum
    have hprod : a * (2 * φ + 1) ≤ 0 := by
      have : 0 ≤ -(a * (2 * φ + 1)) := by simpa [Rat.neg_mul] using hnonneg
      simpa [Rat.neg_zero] using Rat.neg_le_neg this
    rw [Rat.mul_add, Rat.mul_comm a (2 * φ), Rat.mul_one] at hprod
    have hshift := (Rat.add_le_add_right (a := 2 * φ * a + a) (b := 0) (c := -a)).mpr hprod
    simpa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.zero_add] using hshift

theorem helstrom_attains (δ : List Rat) :
    sumTrDiag (helstromWitness δ) δ = sumAbsDiag δ := by
  induction δ with
  | nil => rfl
  | cons a as ih =>
    simp only [helstromWitness, sumTrDiag, sumAbsDiag, trDiag_eq, ih]
    calc
      2 * ((1 / 2) * rsign a) * a + sumAbsDiag as
          = (2 * (1 / 2)) * rsign a * a + sumAbsDiag as := by rw [← Rat.mul_assoc]
      _ = rsign a * a + sumAbsDiag as := by rw [two_mul_half, Rat.one_mul]
      _ = Rat.abs a + sumAbsDiag as := by rw [rsign_abs]

theorem sumAbs_nonneg : ∀ δ : List Rat, 0 ≤ sumAbsDiag δ
  | [] => Rat.le_refl
  | a :: as => Rat.add_nonneg (Rat.abs_nonneg (x := a)) (sumAbs_nonneg as)

theorem helstrom_bound (φ δ : List Rat) (h : ∀ p, p ∈ φ → Rat.abs p ≤ 1 / 2) :
    sumTrDiag φ δ ≤ sumAbsDiag δ := by
  induction δ generalizing φ with
  | nil =>
    cases φ <;> simp [sumTrDiag, sumAbsDiag]
  | cons a as ih =>
    cases φ with
    | nil =>
      simp [sumTrDiag, sumAbsDiag]
      exact Rat.add_nonneg (Rat.abs_nonneg (x := a)) (sumAbs_nonneg as)
    | cons p ps =>
      have hp : Rat.abs p ≤ 1 / 2 := h p (by simp)
      have htail : ∀ q, q ∈ ps → Rat.abs q ≤ 1 / 2 :=
        fun q hq => h q (List.mem_cons_of_mem p hq)
      have h1 := trDiag_le p a hp
      have h2 := ih ps htail
      simpa [sumTrDiag, sumAbsDiag] using rat_add_le_add h1 h2

/-- 050 C6. On traceless diagonal stalks, `Φ_Q` is the max trace pairing
against witnesses `‖φ‖_∞ ≤ 1/2`, attained at `φ = (1/2) sign(δ)`. -/
theorem po050_c6 (δ : List Rat) :
    sumTrDiag (helstromWitness δ) δ = sumAbsDiag δ ∧
      ∀ φ, (∀ p, p ∈ φ → Rat.abs p ≤ 1 / 2) → sumTrDiag φ δ ≤ sumAbsDiag δ :=
  ⟨helstrom_attains δ, fun φ h => helstrom_bound φ δ h⟩

/-- A channel that does not raise absolute value does not raise
the half-trace gauge. -/
theorem po050_c7 (lam : Int → Int) (hcont : ∀ x, iabs (lam x) ≤ iabs x) (x : Int) :
    halfTrace (lam x) ≤ halfTrace x :=
  halfTrace_antitone (hcont x)

/-- Quotient comparison on one repair: an intertwining contractive
cochain map does not raise the repaired half-trace cost. -/
theorem po050_c8 (lam0 lam1 d0 d0' : Int → Int)
    (hlin : ∀ x y, lam1 (x - y) = lam1 x - lam1 y)
    (hinter : ∀ v, lam1 (d0 v) = d0' (lam0 v))
    (hcont : ∀ x, iabs (lam1 x) ≤ iabs x)
    (δ α : Int) :
    lam1 (δ - d0 α) = lam1 δ - d0' (lam0 α) ∧
      halfTrace (lam1 (δ - d0 α)) ≤ halfTrace (δ - d0 α) := by
  constructor
  · rw [hlin, hinter]
  · exact halfTrace_antitone (hcont (δ - d0 α))

/-- Quantum signature bound on the diagonal: half-trace of a
scalar 2-cell is at most the cell size times the half-trace gauge. -/
theorem po050_c9 (d1 h : Int) :
    halfTrace (d1 * h) ≤ (iabs d1 : Rat) * halfTrace h := by
  unfold halfTrace
  rw [iabs_mul]
  grind

/-- Column-stochastic `2×2` kernel, entries `(a00, a01, a10, a11)`. -/
abbrev K4 := Nat × Nat × Nat × Nat

def colStoch (k : K4) : Prop :=
  k.1 + k.2.2.1 = 1 ∧ k.2.1 + k.2.2.2 = 1

def kid : K4 := (1, 0, 0, 1)

theorem kid_stoch : colStoch kid := by
  simp [colStoch, kid]

def kcomp (k l : K4) : K4 :=
  (k.1 * l.1 + k.2.1 * l.2.2.1,
   k.1 * l.2.1 + k.2.1 * l.2.2.2,
   k.2.2.1 * l.1 + k.2.2.2 * l.2.2.1,
   k.2.2.1 * l.2.1 + k.2.2.2 * l.2.2.2)

theorem kcomp_stoch (k l : K4) (hk : colStoch k) (hl : colStoch l) :
    colStoch (kcomp k l) := by
  obtain ⟨hk0, hk1⟩ := hk
  obtain ⟨hl0, hl1⟩ := hl
  constructor
  · calc
      (k.1 * l.1 + k.2.1 * l.2.2.1) + (k.2.2.1 * l.1 + k.2.2.2 * l.2.2.1)
          = (k.1 * l.1 + k.2.2.1 * l.1) + (k.2.1 * l.2.2.1 + k.2.2.2 * l.2.2.1) := by ac_rfl
      _ = (k.1 + k.2.2.1) * l.1 + (k.2.1 + k.2.2.2) * l.2.2.1 := by
            rw [← Nat.add_mul, ← Nat.add_mul]
      _ = 1 * l.1 + 1 * l.2.2.1 := by rw [hk0, hk1]
      _ = l.1 + l.2.2.1 := by simp
      _ = 1 := hl0
  · calc
      (k.1 * l.2.1 + k.2.1 * l.2.2.2) + (k.2.2.1 * l.2.1 + k.2.2.2 * l.2.2.2)
          = (k.1 * l.2.1 + k.2.2.1 * l.2.1) + (k.2.1 * l.2.2.2 + k.2.2.2 * l.2.2.2) := by ac_rfl
      _ = (k.1 + k.2.2.1) * l.2.1 + (k.2.1 + k.2.2.2) * l.2.2.2 := by
            rw [← Nat.add_mul, ← Nat.add_mul]
      _ = 1 * l.2.1 + 1 * l.2.2.2 := by rw [hk0, hk1]
      _ = l.2.1 + l.2.2.2 := by simp
      _ = 1 := hl1

def kapply (k : K4) (p q : Nat) : Nat × Nat :=
  (k.1 * p + k.2.1 * q, k.2.2.1 * p + k.2.2.2 * q)

theorem kapply_total (k : K4) (hk : colStoch k) (p q : Nat) :
    (kapply k p q).1 + (kapply k p q).2 = p + q := by
  obtain ⟨hk0, hk1⟩ := hk
  calc
    (k.1 * p + k.2.1 * q) + (k.2.2.1 * p + k.2.2.2 * q)
        = (k.1 * p + k.2.2.1 * p) + (k.2.1 * q + k.2.2.2 * q) := by ac_rfl
    _ = (k.1 + k.2.2.1) * p + (k.2.1 + k.2.2.2) * q := by
          rw [← Nat.add_mul, ← Nat.add_mul]
    _ = 1 * p + 1 * q := by rw [hk0, hk1]
    _ = p + q := by simp

theorem kid_apply (p q : Nat) : kapply kid p q = (p, q) := by
  simp [kapply, kid]

theorem kcomp_apply (k l : K4) (p q : Nat) :
    kapply (kcomp k l) p q = kapply k (kapply l p q).1 (kapply l p q).2 := by
  simp [kapply, kcomp, Prod.ext_iff]
  grind

theorem kcomp_assoc (k l m : K4) : kcomp (kcomp k l) m = kcomp k (kcomp l m) := by
  simp [kcomp, Prod.ext_iff]
  grind

/-- Stochastic kernels preserve the total mass, contain an identity,
and compose associatively. -/
theorem po050_qm082_c1 (k l m : K4) (hk : colStoch k) (hl : colStoch l) (p q : Nat) :
    (kapply k p q).1 + (kapply k p q).2 = p + q ∧
      kapply kid p q = (p, q) ∧
      colStoch kid ∧
      colStoch (kcomp k l) ∧
      kapply (kcomp k l) p q = kapply k (kapply l p q).1 (kapply l p q).2 ∧
      kcomp (kcomp k l) m = kcomp k (kcomp l m) :=
  ⟨kapply_total k hk p q, kid_apply p q, kid_stoch, kcomp_stoch k l hk hl,
    kcomp_apply k l p q, kcomp_assoc k l m⟩

/-- Kraus completeness on two inputs makes the population-shadow
columns sum to one. -/
theorem po050_qm082_c2
    (a0 b0 a1 b1 c0 d0 c1 d1 : Nat)
    (h0 : a0 + b0 + a1 + b1 = 1)
    (h1 : c0 + d0 + c1 + d1 = 1) :
    (a0 + a1) + (b0 + b1) = 1 ∧ (c0 + c1) + (d0 + d1) = 1 := by
  omega

def po050_c2_standard : ScopeFence
    "Trace distance is CPTP-contractive and equals the Helstrom maximum over effects" :=
  ⟨()⟩

def po050_d2 : ScopeFence
    "The gauge is part of the observer geometry" :=
  ⟨()⟩

def po050_qm081_c4 : ScopeFence
    "The trace norm contracts under CPTP maps" :=
  ⟨()⟩

def po050_qm081_c6 : ScopeFence
    "Petz metrics, relative entropies, and fidelity are further CPTP-monotone metrics" :=
  ⟨()⟩

def po050_qm082_c3 : ScopeFence
    "The population shadow records population transport only; coherence transport is the non-commutative lift" :=
  ⟨()⟩

def po050_enc0246 : PackagingOnly "ENC-0246" := ⟨()⟩
def po050_enc0247 : PackagingOnly "ENC-0247" := ⟨()⟩
def po050_enc1055 : PackagingOnly "ENC-1055" := ⟨()⟩
def po050_enc1127 : PackagingOnly "ENC-1127" := ⟨()⟩
def po050_gs003 : PackagingOnly "GS-003" := ⟨()⟩
def po050_ob_e19_2 : PackagingOnly "OB-E19-2" := ⟨()⟩
def po050_ob_e19_5 : PackagingOnly "OB-E19-5" := ⟨()⟩
def po050_ob_e19_6 : PackagingOnly "OB-E19-6" := ⟨()⟩
def po050_ob_e19_7 : PackagingOnly "OB-E19-7" := ⟨()⟩
def po050_ob_e19_8 : PackagingOnly "OB-E19-8" := ⟨()⟩
def po050_pkt_epoch19 : PackagingOnly "PKT-20260722-RES-EPOCH19" := ⟨()⟩

end Aleph.Discovery

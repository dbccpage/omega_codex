import MUBN6Full.Model
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# MUBN6Full.IntervalSoundness

Exact rational interval arithmetic (`RatInterval`, `ComplexRatBox`), certified rational Taylor
enclosures for `exp(2πi θ)` via `Complex.exp_bound'` and quadrant monotonicity, strict
overlap-exclusion soundness (`|⟨h_c, v⟩|^2 ≠ 6`, normalized `≠ 1/6`), and a fixed-scale `Int`
bridge (`Span`, `Rect`) so kernel `decide` executes purely in `Int` with zero `Nat.gcd`.
-/

namespace MUBN6Full

open scoped BigOperators

noncomputable section

/-! ## Rational intervals (`RatInterval`) -/

/-- Closed rational interval `[lo, hi]` with `lo ≤ hi`. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ
  le : lo ≤ hi := by decide
  deriving Repr, DecidableEq

namespace RatInterval

def mem (x : ℝ) (I : RatInterval) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def const (q : ℚ) : RatInterval :=
  ⟨q, q, le_rfl⟩

def unitInterval : RatInterval :=
  ⟨-1, 1, by norm_num⟩

def zeroOne : RatInterval :=
  ⟨0, 1, by norm_num⟩

def add (a b : RatInterval) : RatInterval :=
  ⟨a.lo + b.lo, a.hi + b.hi, add_le_add a.le b.le⟩

def neg (a : RatInterval) : RatInterval :=
  ⟨-a.hi, -a.lo, neg_le_neg a.le⟩

def sub (a b : RatInterval) : RatInterval :=
  ⟨a.lo - b.hi, a.hi - b.lo, sub_le_sub a.le b.le⟩

def mul (a b : RatInterval) : RatInterval :=
  let p := a.lo * b.lo
  let q := a.lo * b.hi
  let r := a.hi * b.lo
  let s := a.hi * b.hi
  ⟨min (min p q) (min r s), max (max p q) (max r s),
    le_trans (min_le_of_left_le (min_le_left p q)) (le_max_of_le_left (le_max_left p q))⟩

def sq (a : RatInterval) : RatInterval :=
  let near := max 0 (max a.lo (-a.hi))
  let far := max (-a.lo) a.hi
  ⟨near * near, far * far, by
    have hfar : 0 ≤ far := by
      have h1 : -a.lo ≤ far := le_max_left _ _
      have h2 : a.hi ≤ far := le_max_right _ _
      linarith [a.le]
    have hnf : near ≤ far := by
      refine max_le hfar (max_le (le_trans a.le (le_max_right _ _)) ?_)
      exact le_trans (neg_le_neg a.le) (le_max_left _ _)
    exact mul_self_le_mul_self (le_max_left _ _) hnf⟩

def hull (a b : RatInterval) : RatInterval :=
  ⟨min a.lo b.lo, max a.hi b.hi,
    le_trans (min_le_left _ _) (le_trans a.le (le_max_left _ _))⟩

def pad (a : RatInterval) (r : ℚ) (hr : 0 ≤ r := by decide) : RatInterval :=
  ⟨a.lo - r, a.hi + r, by linarith [a.le]⟩

def contains (a : RatInterval) (q : ℚ) : Bool :=
  decide (a.lo ≤ q && q ≤ a.hi)

def misses (a : RatInterval) (lo hi : ℚ) : Bool :=
  decide (a.hi < lo || hi < a.lo)

def strictlyMisses (a : RatInterval) (q : ℚ) : Bool :=
  decide (a.hi < q || q < a.lo)

def subset (a b : RatInterval) : Bool :=
  decide (b.lo ≤ a.lo && a.hi ≤ b.hi)

theorem mem_const {q : ℚ} : (const q).mem (q : ℝ) :=
  ⟨le_rfl, le_rfl⟩

theorem mem_add {a b : RatInterval} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  simp only [mem, add, Rat.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem mem_neg {a : RatInterval} {x : ℝ} (hx : a.mem x) :
    a.neg.mem (-x) := by
  simp only [mem, neg, Rat.cast_neg]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem mem_sub {a b : RatInterval} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  simp only [mem, sub, Rat.cast_sub]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private theorem lowerProd {l u x k d : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (ha : d ≤ l * k) (hb : d ≤ u * k) : d ≤ x * k := by
  cases le_total (0 : ℝ) k with
  | inl hk => exact le_trans ha (mul_le_mul_of_nonneg_right hl hk)
  | inr hk => exact le_trans hb (mul_le_mul_of_nonpos_right hu hk)

private theorem upperProd {l u x k d : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (ha : l * k ≤ d) (hb : u * k ≤ d) : x * k ≤ d := by
  cases le_total (0 : ℝ) k with
  | inl hk => exact le_trans (mul_le_mul_of_nonneg_right hu hk) hb
  | inr hk => exact le_trans (mul_le_mul_of_nonpos_right hl hk) ha

theorem mem_mul {a b : RatInterval} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  constructor
  · apply lowerProd hx.1 hx.2 <;> rw [mul_comm _ y] <;> apply lowerProd hy.1 hy.2
    all_goals
      rw [mul_comm]
      exact_mod_cast (by
        simp only [mul]
        first
        | exact min_le_of_left_le (min_le_left _ _)
        | exact min_le_of_left_le (min_le_right _ _)
        | exact min_le_of_right_le (min_le_left _ _)
        | exact min_le_of_right_le (min_le_right _ _) :
        (mul a b).lo ≤ _)
  · apply upperProd hx.1 hx.2 <;> rw [mul_comm _ y] <;> apply upperProd hy.1 hy.2
    all_goals
      rw [mul_comm]
      exact_mod_cast (by
        simp only [mul]
        first
        | exact le_max_of_le_left (le_max_left _ _)
        | exact le_max_of_le_left (le_max_right _ _)
        | exact le_max_of_le_right (le_max_left _ _)
        | exact le_max_of_le_right (le_max_right _ _) :
        _ ≤ (mul a b).hi)

theorem mem_sq {a : RatInterval} {x : ℝ} (hx : a.mem x) :
    a.sq.mem (x * x) := by
  let near : ℚ := max 0 (max a.lo (-a.hi))
  let far : ℚ := max (-a.lo) a.hi
  have hnear0 : (0 : ℝ) ≤ (near : ℝ) := by
    exact_mod_cast (le_max_left (0 : ℚ) (max a.lo (-a.hi)))
  have aux (t : ℝ) (h0 : 0 ≤ t) (h1 : (a.lo : ℝ) ≤ t) (h2 : -(a.hi : ℝ) ≤ t)
      (h3 : t ≤ (far : ℝ)) : a.sq.mem (t * t) := by
    have h4 : (near : ℝ) ≤ t := by
      dsimp [near]
      push_cast
      exact max_le h0 (max_le h1 h2)
    change ((near * near : ℚ) : ℝ) ≤ t * t ∧ t * t ≤ ((far * far : ℚ) : ℝ)
    push_cast
    exact ⟨mul_self_le_mul_self hnear0 h4, mul_self_le_mul_self h0 h3⟩
  cases le_total (0 : ℝ) x with
  | inl hx0 =>
    have hfar : (a.hi : ℝ) ≤ (far : ℝ) := by
      exact_mod_cast (le_max_right (-a.lo) a.hi)
    exact aux x hx0 hx.1 (by linarith [hx.2]) (le_trans hx.2 hfar)
  | inr hx0 =>
    have hxneg : 0 ≤ -x := neg_nonneg.mpr hx0
    have hfar : -(a.lo : ℝ) ≤ (far : ℝ) := by
      exact_mod_cast (le_max_left (-a.lo) a.hi)
    have hsq : (-x) * (-x) = x * x := by ring
    rw [← hsq]
    exact aux (-x) hxneg (by linarith [hx.1]) (neg_le_neg hx.2) (le_trans (neg_le_neg hx.1) hfar)

theorem mem_hull_left {a b : RatInterval} {x : ℝ} (hx : a.mem x) :
    (a.hull b).mem x := by
  simp only [mem, hull, Rat.cast_min, Rat.cast_max]
  exact ⟨le_trans (min_le_left _ _) hx.1, le_trans hx.2 (le_max_left _ _)⟩

theorem mem_hull_right {a b : RatInterval} {x : ℝ} (hx : b.mem x) :
    (a.hull b).mem x := by
  simp only [mem, hull, Rat.cast_min, Rat.cast_max]
  exact ⟨le_trans (min_le_right _ _) hx.1, le_trans hx.2 (le_max_right _ _)⟩

theorem mem_pad {a : RatInterval} {x d : ℝ} {r : ℚ} (hr : 0 ≤ r)
    (hx : a.mem x) (hd : |d| ≤ (r : ℝ)) : (a.pad r hr).mem (x + d) := by
  have h1 : -(r : ℝ) ≤ d := (abs_le.mp hd).1
  have h2 : d ≤ (r : ℝ) := (abs_le.mp hd).2
  simp only [mem, pad, Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem mem_of_subset {a b : RatInterval} {x : ℝ} (hs : a.subset b = true) (hx : a.mem x) :
    b.mem x := by
  simp only [subset, decide_eq_true_eq, Bool.and_eq_true] at hs
  have hlo : (b.lo : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hs.1
  have hhi : (a.hi : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast hs.2
  exact ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩

theorem misses_sound {a : RatInterval} {lo hi : ℚ} {x : ℝ} (hm : a.misses lo hi = true)
    (hx : a.mem x) : ¬ ((lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) := by
  simp only [misses, decide_eq_true_eq, Bool.or_eq_true] at hm
  rintro ⟨hlo, hhi⟩
  cases hm with
  | inl h =>
    have h' : (a.hi : ℝ) < (lo : ℝ) := by exact_mod_cast h
    linarith [hx.2]
  | inr h =>
    have h' : (hi : ℝ) < (a.lo : ℝ) := by exact_mod_cast h
    linarith [hx.1]

theorem strictlyMisses_sound {a : RatInterval} {q : ℚ} {x : ℝ}
    (hm : a.strictlyMisses q = true) (hx : a.mem x) : x ≠ (q : ℝ) := by
  simp only [strictlyMisses, decide_eq_true_eq, Bool.or_eq_true] at hm
  intro hxq
  subst hxq
  cases hm with
  | inl h =>
    have h' : (a.hi : ℝ) < (q : ℝ) := by exact_mod_cast h
    linarith [hx.2]
  | inr h =>
    have h' : (q : ℝ) < (a.lo : ℝ) := by exact_mod_cast h
    linarith [hx.1]

end RatInterval

/-! ## Complex rational boxes (`ComplexRatBox`) -/

structure ComplexRatBox where
  re : RatInterval
  im : RatInterval
  deriving Repr, DecidableEq

namespace ComplexRatBox

def mem (z : ℂ) (B : ComplexRatBox) : Prop :=
  B.re.mem z.re ∧ B.im.mem z.im

def const (r i : ℚ) : ComplexRatBox :=
  ⟨RatInterval.const r, RatInterval.const i⟩

def add (a b : ComplexRatBox) : ComplexRatBox :=
  ⟨a.re.add b.re, a.im.add b.im⟩

def neg (a : ComplexRatBox) : ComplexRatBox :=
  ⟨a.re.neg, a.im.neg⟩

def sub (a b : ComplexRatBox) : ComplexRatBox :=
  ⟨a.re.sub b.re, a.im.sub b.im⟩

def conjugate (a : ComplexRatBox) : ComplexRatBox :=
  ⟨a.re, a.im.neg⟩

def mul (a b : ComplexRatBox) : ComplexRatBox :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩

def normSq (a : ComplexRatBox) : RatInterval :=
  a.re.sq.add a.im.sq

def hull (a b : ComplexRatBox) : ComplexRatBox :=
  ⟨a.re.hull b.re, a.im.hull b.im⟩

def pad (a : ComplexRatBox) (r : ℚ) (hr : 0 ≤ r := by decide) : ComplexRatBox :=
  ⟨a.re.pad r hr, a.im.pad r hr⟩

def unitBox : ComplexRatBox :=
  ⟨RatInterval.unitInterval, RatInterval.unitInterval⟩

def sumBox : {n : ℕ} → (Fin n → ComplexRatBox) → ComplexRatBox
  | 0, _ => ComplexRatBox.const 0 0
  | _ + 1, f => (f 0).add (sumBox (fun i => f i.succ))

def dot {n : ℕ} (u v : Fin n → ComplexRatBox) : ComplexRatBox :=
  sumBox (fun k => (u k).conjugate.mul (v k))

theorem mem_const {r i : ℚ} : (const r i).mem ((r : ℂ) + (i : ℂ) * Complex.I) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [const, RatInterval.const]

theorem mem_add {a b : ComplexRatBox} {z w : ℂ} (hz : a.mem z) (hw : b.mem w) :
    (a.add b).mem (z + w) := by
  refine ⟨?_, ?_⟩
  · simpa [add, Complex.add_re] using RatInterval.mem_add hz.1 hw.1
  · simpa [add, Complex.add_im] using RatInterval.mem_add hz.2 hw.2

theorem mem_neg {a : ComplexRatBox} {z : ℂ} (hz : a.mem z) :
    a.neg.mem (-z) := by
  refine ⟨?_, ?_⟩
  · simpa [neg, Complex.neg_re] using RatInterval.mem_neg hz.1
  · simpa [neg, Complex.neg_im] using RatInterval.mem_neg hz.2

theorem mem_sub {a b : ComplexRatBox} {z w : ℂ} (hz : a.mem z) (hw : b.mem w) :
    (a.sub b).mem (z - w) := by
  refine ⟨?_, ?_⟩
  · simpa [sub, Complex.sub_re] using RatInterval.mem_sub hz.1 hw.1
  · simpa [sub, Complex.sub_im] using RatInterval.mem_sub hz.2 hw.2

theorem mem_conjugate {a : ComplexRatBox} {z : ℂ} (hz : a.mem z) :
    a.conjugate.mem (star z) := by
  refine ⟨?_, ?_⟩
  · simpa [conjugate, Complex.conj_re] using hz.1
  · simpa [conjugate, Complex.conj_im] using RatInterval.mem_neg hz.2

theorem mem_mul {a b : ComplexRatBox} {z w : ℂ} (hz : a.mem z) (hw : b.mem w) :
    (a.mul b).mem (z * w) := by
  refine ⟨?_, ?_⟩
  · simpa [mul, Complex.mul_re] using
      RatInterval.mem_sub (RatInterval.mem_mul hz.1 hw.1) (RatInterval.mem_mul hz.2 hw.2)
  · simpa [mul, Complex.mul_im] using
      RatInterval.mem_add (RatInterval.mem_mul hz.1 hw.2) (RatInterval.mem_mul hz.2 hw.1)

theorem mem_normSq {a : ComplexRatBox} {z : ℂ} (hz : a.mem z) :
    a.normSq.mem (Complex.normSq z) := by
  rw [Complex.normSq_apply]
  exact RatInterval.mem_add (RatInterval.mem_sq hz.1) (RatInterval.mem_sq hz.2)

theorem mem_hull_left {a b : ComplexRatBox} {z : ℂ} (hz : a.mem z) :
    (a.hull b).mem z :=
  ⟨RatInterval.mem_hull_left hz.1, RatInterval.mem_hull_left hz.2⟩

theorem mem_hull_right {a b : ComplexRatBox} {z : ℂ} (hz : b.mem z) :
    (a.hull b).mem z :=
  ⟨RatInterval.mem_hull_right hz.1, RatInterval.mem_hull_right hz.2⟩

theorem mem_pad {a : ComplexRatBox} {z d : ℂ} {r : ℚ} (hr : 0 ≤ r)
    (hz : a.mem z) (hdRe : |d.re| ≤ (r : ℝ)) (hdIm : |d.im| ≤ (r : ℝ)) :
    (a.pad r hr).mem (z + d) := by
  refine ⟨?_, ?_⟩
  · simpa [pad, Complex.add_re] using RatInterval.mem_pad hr hz.1 hdRe
  · simpa [pad, Complex.add_im] using RatInterval.mem_pad hr hz.2 hdIm

theorem mem_sumBox : ∀ {n : ℕ} (f : Fin n → ComplexRatBox) (x : Fin n → ℂ),
    (∀ i, (f i).mem (x i)) → (sumBox f).mem (∑ i, x i)
  | 0, _, _, _ => by
    simp only [sumBox, Finset.univ_eq_empty, Finset.sum_empty]
    simpa using (mem_const (r := 0) (i := 0))
  | n + 1, f, x, hx => by
    rw [Fin.sum_univ_succ]
    exact mem_add (hx 0) (mem_sumBox (fun i => f i.succ) (fun i => x i.succ) (fun i => hx i.succ))

theorem mem_dot {n : ℕ} {u v : Fin n → ComplexRatBox} {x y : Fin n → ℂ}
    (hx : ∀ i, (u i).mem (x i)) (hy : ∀ i, (v i).mem (y i)) :
    (dot u v).mem (∑ i, star (x i) * y i) :=
  mem_sumBox _ _ (fun i => mem_mul (mem_conjugate (hx i)) (hy i))

end ComplexRatBox

/-! ## Strict overlap-exclusion soundness -/

/-- If a `ComplexRatBox` enclosing `∑ k, star (h k) * v k` strictly misses `6` in `normSq`,
then `Complex.normSq (∑ k, star (h k) * v k) ≠ 6`. -/
theorem strict_overlap_exclusion_unnorm {B : ComplexRatBox} {h v : Coord → ℂ}
    (hB : B.mem (∑ k, star (h k) * v k)) (hMiss : B.normSq.strictlyMisses 6 = true) :
    Complex.normSq (∑ k, star (h k) * v k) ≠ 6 := by
  have hmem := ComplexRatBox.mem_normSq hB
  simpa using RatInterval.strictlyMisses_sound hMiss hmem

/-- Normalized version: strict unnormalized exclusion implies
`Complex.normSq (inner ℂ (colVec (scale H) c) w) ≠ 1/6`. -/
theorem strict_overlap_exclusion_norm {H : CMatrix} {c : Coord} {u : ℂ}
    (hu : Complex.normSq u = 1) {v : Coord → ℂ} {B : ComplexRatBox}
    (hB : B.mem (∑ r : Coord, star (H r c) * v r))
    (hMiss : B.normSq.strictlyMisses 6 = true) :
    Complex.normSq (inner ℂ (colVec (scale H) c)
      ((u * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 v)) ≠ (1 : ℝ) / 6 := by
  rw [overlap_col_unnorm_of_dephased H c hu v]
  have hne := strict_overlap_exclusion_unnorm hB hMiss
  intro hEq
  apply hne
  linarith

/-! ## Certified `π` and rational Taylor bounds for `cos(2π θ)` and `sin(2π θ)` -/

/-- Tight 20-digit enclosure of `π` from `Real.pi_gt_d20` and `Real.pi_lt_d20`. -/
def piRat : RatInterval :=
  ⟨314159265358979323846 / 10 ^ 20, 314159265358979323847 / 10 ^ 20, by norm_num⟩

theorem piRat_mem : piRat.mem Real.pi := by
  have hlo : ((314159265358979323846 / 10 ^ 20 : ℚ) : ℝ) = 3.14159265358979323846 := by norm_num
  have hhi : ((314159265358979323847 / 10 ^ 20 : ℚ) : ℝ) = 3.14159265358979323847 := by norm_num
  exact ⟨le_of_lt (hlo ▸ Real.pi_gt_d20), le_of_lt (hhi ▸ Real.pi_lt_d20)⟩

/-- Compact 8-digit enclosure of `π` for fast kernel `decide` checks. -/
def piRat8 : RatInterval :=
  ⟨314159265 / 10 ^ 8, 314159266 / 10 ^ 8, by norm_num⟩

theorem piRat8_mem : piRat8.mem Real.pi := by
  have hlo : ((314159265 / 10 ^ 8 : ℚ) : ℝ) < 3.14159265358979323846 := by norm_num
  have hhi : (3.14159265358979323847 : ℝ) < ((314159266 / 10 ^ 8 : ℚ) : ℝ) := by norm_num
  exact ⟨le_of_lt (lt_trans hlo Real.pi_gt_d20), le_of_lt (lt_trans Real.pi_lt_d20 hhi)⟩

def cosTaylorRat (k : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range k, ((-1 : ℚ) ^ j) * x ^ (2 * j) / ((2 * j).factorial : ℚ)

def sinTaylorRat (k : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range k, ((-1 : ℚ) ^ j) * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℚ)

private lemma i_pow_two_mul (k : ℕ) : (Complex.I : ℂ) ^ (2 * k) = (-1 : ℂ) ^ k := by
  rw [pow_mul, Complex.I_sq]

private lemma i_pow_two_mul_add_one (k : ℕ) :
    (Complex.I : ℂ) ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I := by
  rw [pow_succ, i_pow_two_mul]

theorem taylor_sum_eq (k : ℕ) (x : ℚ) :
    (∑ m ∈ Finset.range (2 * k), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) =
      (cosTaylorRat k x : ℂ) + (sinTaylorRat k x : ℂ) * Complex.I := by
  induction k with
  | zero =>
    simp [cosTaylorRat, sinTaylorRat]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [cosTaylorRat, sinTaylorRat, Finset.sum_range_succ]
    push_cast
    rw [mul_pow, mul_pow, i_pow_two_mul, i_pow_two_mul_add_one]
    ring

theorem cos_taylor_bound {k : ℕ} {x : ℚ}
    (hx : |x| / ((2 * k + 1 : ℕ) : ℚ) ≤ 1 / 2) :
    |Real.cos (x : ℝ) - (cosTaylorRat k x : ℝ)| ≤
      |(x : ℝ)| ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := by
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |(x : ℝ)| := by simp
  have hxQ : |x| / ((2 * k).succ : ℚ) ≤ 1 / 2 := by simpa [Nat.succ_eq_add_one] using hx
  have hxR : |(x : ℝ)| / ((2 * k).succ : ℝ) ≤ 1 / 2 := by
    rw [← Rat.cast_le (K := ℝ)] at hxQ
    push_cast at hxQ
    simpa [Nat.succ_eq_add_one] using hxQ
  have hx' : ‖(x : ℂ) * Complex.I‖ / ((2 * k).succ : ℝ) ≤ 1 / 2 := by
    rw [hnorm]; exact hxR
  have hbound := Complex.exp_bound' hx'
  have hre : (Complex.exp ((x : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range (2 * k), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      Real.cos (x : ℝ) - (cosTaylorRat k x : ℝ) := by
    rw [Complex.sub_re, taylor_sum_eq,
      show (x : ℂ) * Complex.I = ((x : ℝ) : ℂ) * Complex.I by norm_cast,
      Complex.exp_ofReal_mul_I_re]
    simp
  rw [← hre]
  calc
    |(Complex.exp ((x : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range (2 * k), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re|
      ≤ ‖Complex.exp ((x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range (2 * k), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖(x : ℂ) * Complex.I‖ ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := hbound
    _ = |(x : ℝ)| ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := by rw [hnorm]

theorem sin_taylor_bound {k : ℕ} {x : ℚ}
    (hx : |x| / ((2 * k + 1 : ℕ) : ℚ) ≤ 1 / 2) :
    |Real.sin (x : ℝ) - (sinTaylorRat k x : ℝ)| ≤
      |(x : ℝ)| ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := by
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |(x : ℝ)| := by simp
  have hxQ : |x| / ((2 * k).succ : ℚ) ≤ 1 / 2 := by simpa [Nat.succ_eq_add_one] using hx
  have hxR : |(x : ℝ)| / ((2 * k).succ : ℝ) ≤ 1 / 2 := by
    rw [← Rat.cast_le (K := ℝ)] at hxQ
    push_cast at hxQ
    simpa [Nat.succ_eq_add_one] using hxQ
  have hx' : ‖(x : ℂ) * Complex.I‖ / ((2 * k).succ : ℝ) ≤ 1 / 2 := by
    rw [hnorm]; exact hxR
  have hbound := Complex.exp_bound' hx'
  have him : (Complex.exp ((x : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range (2 * k), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
      Real.sin (x : ℝ) - (sinTaylorRat k x : ℝ) := by
    rw [Complex.sub_im, taylor_sum_eq,
      show (x : ℂ) * Complex.I = ((x : ℝ) : ℂ) * Complex.I by norm_cast,
      Complex.exp_ofReal_mul_I_im]
    simp
  rw [← him]
  calc
    |(Complex.exp ((x : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range (2 * k), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im|
      ≤ ‖Complex.exp ((x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range (2 * k), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ :=
        Complex.abs_im_le_norm _
    _ ≤ ‖(x : ℂ) * Complex.I‖ ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := hbound
    _ = |(x : ℝ)| ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := by rw [hnorm]

/-- Uniform error bound for degree-14 (`k = 7`) Taylor approximation on `|x| ≤ 8 / 5`. -/
private lemma cos_taylor7_err_le {x : ℚ} (hx : |x| ≤ 8 / 5) :
    |Real.cos (x : ℝ) - (cosTaylorRat 7 x : ℝ)| ≤ ((1 : ℚ) / 10 ^ 7 : ℝ) := by
  have hstep : |x| / ((2 * 7 + 1 : ℕ) : ℚ) ≤ 1 / 2 := by
    have : (15 : ℚ) > 0 := by norm_num
    nlinarith
  have h1 := cos_taylor_bound (k := 7) hstep
  have hxR : |(x : ℝ)| ≤ (8 / 5 : ℝ) := by
    rw [← Rat.cast_le (K := ℝ)] at hx
    push_cast at hx
    exact hx
  have h2 : |(x : ℝ)| ^ 14 / ((14 : ℕ).factorial : ℝ) * 2 ≤
      (((8 / 5 : ℚ) ^ 14 / ((14 : ℕ).factorial : ℚ) * 2 : ℚ) : ℝ) := by
    push_cast
    gcongr
  have h3 : ((8 / 5 : ℚ) ^ 14 / ((14 : ℕ).factorial : ℚ) * 2 : ℚ) ≤ 1 / 10 ^ 7 := by
    norm_num [Nat.factorial]
  have h3' : (((8 / 5 : ℚ) ^ 14 / ((14 : ℕ).factorial : ℚ) * 2 : ℚ) : ℝ) ≤ ((1 : ℚ) / 10 ^ 7 : ℝ) := by
    exact_mod_cast h3
  exact le_trans h1 (le_trans h2 h3')

/-- Certified enclosure of `cos(2π t)` for any rational `t` (tight `~2 * 10^-7` when `0 ≤ t ≤ 1/4`). -/
def cos2PiPoint (t : ℚ) : RatInterval :=
  if h : 0 ≤ t ∧ t ≤ 1 / 4 then
    let xLo := 2 * piRat8.lo * t
    let xHi := 2 * piRat8.hi * t
    let xMid := (xLo + xHi) / 2
    let c := cosTaylorRat 7 xMid
    let err := (xHi - xLo) / 2 + 1 / 10 ^ 7
    ⟨c - err, c + err, by
      have h0 : 0 ≤ err := by
        dsimp [err, xLo, xHi, piRat8]
        nlinarith [h.1]
      linarith⟩
  else
    RatInterval.unitInterval

theorem cos2PiPoint_mem (t : ℚ) :
    (cos2PiPoint t).mem (Real.cos (2 * Real.pi * (t : ℝ))) := by
  by_cases h : 0 ≤ t ∧ t ≤ 1 / 4
  · simp only [cos2PiPoint, dite_eq_left_of_eq_true (eq_true h)]
    have hpi := piRat8_mem
    have hxLo : ((2 * piRat8.lo * t : ℚ) : ℝ) ≤ 2 * Real.pi * (t : ℝ) := by
      push_cast
      have ht : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h.1
      nlinarith [hpi.1]
    have hxHi : 2 * Real.pi * (t : ℝ) ≤ ((2 * piRat8.hi * t : ℚ) : ℝ) := by
      push_cast
      have ht : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h.1
      nlinarith [hpi.2]
    push_cast at hxLo hxHi
    let xLo := 2 * piRat8.lo * t
    let xHi := 2 * piRat8.hi * t
    let xMid := (xLo + xHi) / 2
    have hLip : |Real.cos (2 * Real.pi * (t : ℝ)) - Real.cos (xMid : ℝ)| ≤
        (((xHi - xLo) / 2 : ℚ) : ℝ) := by
      have h1 := Real.abs_cos_sub_cos_le (2 * Real.pi * (t : ℝ)) (xMid : ℝ)
      have h2 : |2 * Real.pi * (t : ℝ) - (xMid : ℝ)| ≤ (((xHi - xLo) / 2 : ℚ) : ℝ) := by
        dsimp [xMid, xLo, xHi]
        push_cast
        rw [abs_le]
        constructor <;> linarith
      exact le_trans h1 h2
    have hxMid_bound : |xMid| ≤ 8 / 5 := by
      dsimp [xMid, xLo, xHi, piRat8]
      rw [abs_le]
      constructor <;> nlinarith [h.1, h.2]
    have hTay := cos_taylor7_err_le hxMid_bound
    have hTot : |Real.cos (2 * Real.pi * (t : ℝ)) - (cosTaylorRat 7 xMid : ℝ)| ≤
        (((xHi - xLo) / 2 + 1 / 10 ^ 7 : ℚ) : ℝ) := by
      calc
        |Real.cos (2 * Real.pi * (t : ℝ)) - (cosTaylorRat 7 xMid : ℝ)|
          = |(Real.cos (2 * Real.pi * (t : ℝ)) - Real.cos (xMid : ℝ)) +
              (Real.cos (xMid : ℝ) - (cosTaylorRat 7 xMid : ℝ))| := by ring_nf
        _ ≤ |Real.cos (2 * Real.pi * (t : ℝ)) - Real.cos (xMid : ℝ)| +
              |Real.cos (xMid : ℝ) - (cosTaylorRat 7 xMid : ℝ)| := abs_add_le _ _
        _ ≤ (((xHi - xLo) / 2 : ℚ) : ℝ) + ((1 : ℚ) / 10 ^ 7 : ℝ) := add_le_add hLip hTay
        _ = (((xHi - xLo) / 2 + 1 / 10 ^ 7 : ℚ) : ℝ) := by push_cast; ring
    have hAB := abs_le.mp hTot
    dsimp [xMid, xLo, xHi] at hAB
    push_cast at hAB
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith [hAB.1, hAB.2]
  · simp only [cos2PiPoint, dite_eq_right_of_eq_false (eq_false h),
      RatInterval.mem, RatInterval.unitInterval]
    push_cast
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Certified enclosure of `exp(2πi θ)` for `θ ∈ [tLo, tHi] ⊆ [0, 1/4]` using endpoint monotonicity. -/
def exp2PiIBoxQuad0 (tLo tHi : ℚ) (_hle : tLo ≤ tHi) (_h0 : 0 ≤ tLo) (_h1 : tHi ≤ 1 / 4) :
    ComplexRatBox :=
  let cLo := (cos2PiPoint tHi).lo
  let cHi := (cos2PiPoint tLo).hi
  let sLo := (cos2PiPoint (1 / 4 - tLo)).lo
  let sHi := (cos2PiPoint (1 / 4 - tHi)).hi
  ⟨⟨min cLo cHi, max cLo cHi, min_le_max⟩,
   ⟨min sLo sHi, max sLo sHi, min_le_max⟩⟩

theorem exp2PiIBoxQuad0_mem {tLo tHi : ℚ} (hle : tLo ≤ tHi) (h0 : 0 ≤ tLo) (h1 : tHi ≤ 1 / 4)
    {t : ℝ} (htLo : (tLo : ℝ) ≤ t) (htHi : t ≤ (tHi : ℝ)) :
    (exp2PiIBoxQuad0 tLo tHi hle h0 h1).mem (Complex.exp (2 * Real.pi * t * Complex.I)) := by
  have h2pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
  have hpi := Real.pi_pos
  have htLoR : (0 : ℝ) ≤ (tLo : ℝ) := by exact_mod_cast h0
  have htHiR : (tHi : ℝ) ≤ (1 / 4 : ℝ) := by
    rw [← Rat.cast_le (K := ℝ)] at h1
    push_cast at h1
    exact h1
  have ht0 : 0 ≤ t := le_trans htLoR htLo
  have ht14 : t ≤ 1 / 4 := le_trans htHi htHiR
  have h_re_lo : ((cos2PiPoint tHi).lo : ℝ) ≤ Real.cos (2 * Real.pi * t) := by
    have hm := (cos2PiPoint_mem tHi).1
    have hcos : Real.cos (2 * Real.pi * (tHi : ℝ)) ≤ Real.cos (2 * Real.pi * t) := by
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨mul_nonneg h2pi_nonneg ht0, by nlinarith⟩
      · exact ⟨mul_nonneg h2pi_nonneg (le_trans htLoR (by exact_mod_cast hle)), by nlinarith⟩
      · exact mul_le_mul_of_nonneg_left htHi h2pi_nonneg
    exact le_trans hm hcos
  have h_re_hi : Real.cos (2 * Real.pi * t) ≤ ((cos2PiPoint tLo).hi : ℝ) := by
    have hm := (cos2PiPoint_mem tLo).2
    have hcos : Real.cos (2 * Real.pi * t) ≤ Real.cos (2 * Real.pi * (tLo : ℝ)) := by
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨mul_nonneg h2pi_nonneg htLoR, by nlinarith [(by exact_mod_cast hle : (tLo : ℝ) ≤ (tHi : ℝ))]⟩
      · exact ⟨mul_nonneg h2pi_nonneg ht0, by nlinarith⟩
      · exact mul_le_mul_of_nonneg_left htLo h2pi_nonneg
    exact le_trans hcos hm
  have hsin_eq (u : ℝ) : Real.sin (2 * Real.pi * u) = Real.cos (2 * Real.pi * (1 / 4 - u)) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1
    ring
  have h_im_lo : ((cos2PiPoint (1 / 4 - tLo)).lo : ℝ) ≤ Real.sin (2 * Real.pi * t) := by
    rw [hsin_eq t]
    have hm := (cos2PiPoint_mem (1 / 4 - tLo)).1
    have hcos_eq : Real.cos (2 * Real.pi * ((1 / 4 - tLo : ℚ) : ℝ)) ≤
        Real.cos (2 * Real.pi * (1 / 4 - t)) := by
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨by nlinarith, by nlinarith⟩
      · push_cast
        have : (tLo : ℝ) ≤ 1 / 4 := le_trans (by exact_mod_cast hle) htHiR
        exact ⟨by nlinarith, by nlinarith⟩
      · push_cast; nlinarith
    exact le_trans hm hcos_eq
  have h_im_hi : Real.sin (2 * Real.pi * t) ≤ ((cos2PiPoint (1 / 4 - tHi)).hi : ℝ) := by
    rw [hsin_eq t]
    have hm := (cos2PiPoint_mem (1 / 4 - tHi)).2
    have hcos_eq : Real.cos (2 * Real.pi * (1 / 4 - t)) ≤
        Real.cos (2 * Real.pi * ((1 / 4 - tHi : ℚ) : ℝ)) := by
      apply Real.strictAntiOn_cos.antitoneOn
      · push_cast
        have : (0 : ℝ) ≤ (tHi : ℝ) := le_trans htLoR (by exact_mod_cast hle)
        exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
      · push_cast; nlinarith
    exact le_trans hcos_eq hm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
    dsimp [exp2PiIBoxQuad0]; push_cast
    exact le_trans (min_le_left _ _) h_re_lo
  · rw [show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
    dsimp [exp2PiIBoxQuad0]; push_cast
    exact le_trans h_re_hi (le_max_right _ _)
  · rw [show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    dsimp [exp2PiIBoxQuad0]; push_cast
    exact le_trans (min_le_left _ _) h_im_lo
  · rw [show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    dsimp [exp2PiIBoxQuad0]; push_cast
    exact le_trans h_im_hi (le_max_right _ _)

/-- Rotate a `ComplexRatBox` by `I ^ (q mod 4)`. -/
def rot90 (q : ℤ) (B : ComplexRatBox) : ComplexRatBox :=
  match q % 4 with
  | 0 => B
  | 1 => ⟨B.im.neg, B.re⟩
  | 2 => B.neg
  | _ => ⟨B.im, B.re.neg⟩

private lemma exp_two_pi_div_four_mul_I :
    Complex.exp (2 * Real.pi * ((1 / 4 : ℝ)) * Complex.I) = Complex.I := by
  have h : (2 * Real.pi * ((1 / 4 : ℝ)) * Complex.I : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma exp_int_div_four (q : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * ((q : ℂ) / 4) * Complex.I) = Complex.I ^ (q % 4).toNat := by
  have hq : q = 4 * (q / 4) + q % 4 := (Int.mul_ediv_add_emod q 4).symm
  have hsplit : ((q : ℝ) / 4 : ℝ) = ((q / 4 : ℤ) : ℝ) + ((q % 4 : ℤ) : ℝ) / 4 := by
    have hqR : (q : ℝ) = 4 * ((q / 4 : ℤ) : ℝ) + ((q % 4 : ℤ) : ℝ) := by exact_mod_cast hq
    linarith
  have hsplitC : ((q : ℂ) / 4) = ((q / 4 : ℤ) : ℂ) + ((q % 4 : ℤ) : ℂ) / 4 := by
    have hqC : (q : ℂ) = 4 * ((q / 4 : ℤ) : ℂ) + ((q % 4 : ℤ) : ℂ) := by exact_mod_cast hq
    rw [hqC]; ring
  have harg : (2 * (Real.pi : ℂ) * ((q : ℂ) / 4) * Complex.I) =
      ((q / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
      ((q % 4 : ℤ) : ℂ) * (2 * Real.pi * (1 / 4 : ℝ) * Complex.I) := by
    rw [hsplitC]
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, one_mul]
  have hmod0 : 0 ≤ q % 4 := Int.emod_nonneg q (by decide)
  have hnat : ((q % 4 : ℤ) : ℂ) = ((q % 4).toNat : ℂ) := by
    have : (q % 4 : ℤ) = ((q % 4).toNat : ℤ) := (Int.toNat_of_nonneg hmod0).symm
    exact_mod_cast this
  rw [hnat, Complex.exp_nat_mul, exp_two_pi_div_four_mul_I]

theorem rot90_mem (q : ℤ) {B : ComplexRatBox} {z : ℂ} (hz : B.mem z) :
    (rot90 q B).mem (Complex.I ^ (q % 4).toNat * z) := by
  have hmod0 : 0 ≤ q % 4 := Int.emod_nonneg q (by decide)
  have hmod4 : q % 4 < 4 := Int.emod_lt_of_pos q (by decide)
  rcases (by omega : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3) with h | h | h | h
  · simp [rot90, h, hz]
  · simp only [rot90, h]
    rw [show (1 : ℤ).toNat = 1 from rfl]
    refine ⟨?_, ?_⟩
    · simpa [Complex.mul_re] using RatInterval.mem_neg hz.2
    · simpa [Complex.mul_im] using hz.1
  · simp only [rot90, h]
    have h2 : Complex.I ^ (2 : ℤ).toNat = -1 := by norm_num [Complex.I_sq]
    rw [h2, neg_one_mul]
    exact ComplexRatBox.mem_neg hz
  · simp only [rot90, h]
    have h3 : Complex.I ^ (3 : ℤ).toNat = -Complex.I := by
      norm_num [pow_succ, Complex.I_sq]
    rw [h3]
    refine ⟨?_, ?_⟩
    · simpa [Complex.mul_re] using hz.2
    · simpa [Complex.mul_im] using RatInterval.mem_neg hz.1

private lemma ediv_rat_bounds (r : ℚ) :
    ((r.num / (r.den : ℤ) : ℤ) : ℚ) ≤ r ∧
      r < ((r.num / (r.den : ℤ) + 1 : ℤ) : ℚ) := by
  have hden : (0 : ℤ) < (r.den : ℤ) := Int.natCast_pos.mpr r.pos
  have hdiv : (r.num / (r.den : ℤ)) * (r.den : ℤ) + r.num % (r.den : ℤ) = r.num := by
    rw [mul_comm]; exact Int.mul_ediv_add_emod r.num (r.den : ℤ)
  have hrem0 : 0 ≤ r.num % (r.den : ℤ) := Int.emod_nonneg r.num hden.ne'
  have hrem1 : r.num % (r.den : ℤ) < (r.den : ℤ) := Int.emod_lt_of_pos r.num hden
  have h1 : (r.num / (r.den : ℤ)) * (r.den : ℤ) ≤ r.num := by linarith
  have h2 : r.num < (r.num / (r.den : ℤ) + 1) * (r.den : ℤ) := by linarith
  have h1Q : ((r.num / (r.den : ℤ) : ℤ) : ℚ) * (r.den : ℚ) ≤ (r.num : ℚ) := by exact_mod_cast h1
  have h2Q : (r.num : ℚ) < ((r.num / (r.den : ℤ) + 1 : ℤ) : ℚ) * (r.den : ℚ) := by exact_mod_cast h2
  have hdenQ : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast hden
  have h1' : ((r.num / (r.den : ℤ) : ℤ) : ℚ) ≤ (r.num : ℚ) / (r.den : ℚ) := (le_div_iff₀ hdenQ).mpr h1Q
  have h2' : (r.num : ℚ) / (r.den : ℚ) < ((r.num / (r.den : ℤ) + 1 : ℤ) : ℚ) := (div_lt_iff₀ hdenQ).mpr h2Q
  rw [Rat.num_div_den r] at h1' h2'
  exact ⟨h1', h2'⟩

/-- Certified enclosure of `exp(2πi θ)` over any rational interval `I : RatInterval`. -/
def exp2PiIBox (I : RatInterval) : ComplexRatBox :=
  let r := 4 * I.lo
  let q := r.num / (r.den : ℤ)
  let q4 : ℚ := (q : ℚ) / 4
  let m4 : ℚ := ((q + 1 : ℤ) : ℚ) / 4
  let n4 : ℚ := ((q + 2 : ℤ) : ℚ) / 4
  if h1 : I.hi ≤ m4 then
    let b := ediv_rat_bounds (4 * I.lo)
    have hqlo : q4 ≤ I.lo := by dsimp [q4, q, r]; linarith [b.1]
    have h0 : 0 ≤ I.lo - q4 := sub_nonneg.mpr hqlo
    have hle : I.lo - q4 ≤ I.hi - q4 := sub_le_sub_right I.le q4
    have hhi : I.hi - q4 ≤ 1 / 4 := by dsimp [q4, m4] at h1 ⊢; push_cast at h1 ⊢; linarith
    rot90 q (exp2PiIBoxQuad0 (I.lo - q4) (I.hi - q4) hle h0 hhi)
  else if h2 : I.hi ≤ n4 then
    let b := ediv_rat_bounds (4 * I.lo)
    have hqlo : q4 ≤ I.lo := by dsimp [q4, q, r]; linarith [b.1]
    have hlo_lt : I.lo < m4 := by dsimp [m4, q, r]; linarith [b.2]
    have h0L : 0 ≤ I.lo - q4 := sub_nonneg.mpr hqlo
    have hleL : I.lo - q4 ≤ m4 - q4 := sub_le_sub_right hlo_lt.le q4
    have hhiL : m4 - q4 ≤ 1 / 4 := by dsimp [q4, m4]; push_cast; linarith
    let leftBox := rot90 q (exp2PiIBoxQuad0 (I.lo - q4) (m4 - q4) hleL h0L hhiL)
    have hm_le : m4 ≤ I.hi := le_of_not_ge h1
    have h0R : 0 ≤ (0 : ℚ) := le_rfl
    have hleR : (0 : ℚ) ≤ I.hi - m4 := sub_nonneg.mpr hm_le
    have hhiR : I.hi - m4 ≤ 1 / 4 := by dsimp [m4, n4] at h2 ⊢; push_cast at h2 ⊢; linarith
    let rightBox := rot90 (q + 1) (exp2PiIBoxQuad0 0 (I.hi - m4) hleR h0R hhiR)
    leftBox.hull rightBox
  else
    ComplexRatBox.unitBox

theorem exp2PiIBox_mem (I : RatInterval) {θ : ℝ} (hθ : I.mem θ) :
    (exp2PiIBox I).mem (Complex.exp (2 * Real.pi * θ * Complex.I)) := by
  let r := 4 * I.lo
  let q := r.num / (r.den : ℤ)
  let q4 : ℚ := (q : ℚ) / 4
  let m4 : ℚ := ((q + 1 : ℤ) : ℚ) / 4
  let n4 : ℚ := ((q + 2 : ℤ) : ℚ) / 4
  have rot_shift (k : ℤ) {tLo tHi : ℚ} (hle : tLo ≤ tHi) (h0 : 0 ≤ tLo) (h1 : tHi ≤ 1 / 4)
      (htLo : (tLo : ℝ) ≤ θ - ((k : ℝ) / 4)) (htHi : θ - ((k : ℝ) / 4) ≤ (tHi : ℝ)) :
      (rot90 k (exp2PiIBoxQuad0 tLo tHi hle h0 h1)).mem
        (Complex.exp (2 * Real.pi * θ * Complex.I)) := by
    have hsplit : (2 * Real.pi * θ * Complex.I : ℂ) =
        2 * (Real.pi : ℂ) * ((k : ℂ) / 4) * Complex.I +
        2 * Real.pi * ((θ - (k : ℝ) / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, exp_int_div_four]
    exact rot90_mem k (exp2PiIBoxQuad0_mem hle h0 h1 htLo htHi)
  by_cases h1 : I.hi ≤ m4
  · simp only [exp2PiIBox]
    rw [dite_eq_left_of_eq_true (eq_true h1)]
    have b := ediv_rat_bounds (4 * I.lo)
    have hqlo : q4 ≤ I.lo := by dsimp [q4, q, r]; linarith [b.1]
    have htLo : ((I.lo - q4 : ℚ) : ℝ) ≤ θ - ((q : ℝ) / 4) := by
      dsimp [q4]; push_cast; linarith [hθ.1]
    have htHi : θ - ((q : ℝ) / 4) ≤ ((I.hi - q4 : ℚ) : ℝ) := by
      dsimp [q4]; push_cast; linarith [hθ.2]
    exact rot_shift q (sub_le_sub_right I.le q4) (sub_nonneg.mpr hqlo)
      (by dsimp [q4, m4] at h1 ⊢; push_cast at h1 ⊢; linarith) htLo htHi
  · by_cases h2 : I.hi ≤ n4
    · simp only [exp2PiIBox]
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
      have b := ediv_rat_bounds (4 * I.lo)
      have hqlo : q4 ≤ I.lo := by dsimp [q4, q, r]; linarith [b.1]
      have hlo_lt : I.lo < m4 := by dsimp [m4, q, r]; linarith [b.2]
      cases le_total θ (m4 : ℝ) with
      | inl hθm =>
        apply ComplexRatBox.mem_hull_left
        have htLo : ((I.lo - q4 : ℚ) : ℝ) ≤ θ - ((q : ℝ) / 4) := by
          dsimp [q4]; push_cast; linarith [hθ.1]
        have htHi : θ - ((q : ℝ) / 4) ≤ ((m4 - q4 : ℚ) : ℝ) := by
          dsimp [q4, m4] at hθm ⊢; push_cast at hθm ⊢; linarith
        exact rot_shift q (sub_le_sub_right hlo_lt.le q4) (sub_nonneg.mpr hqlo)
          (by dsimp [q4, m4]; push_cast; linarith) htLo htHi
      | inr hθm =>
        apply ComplexRatBox.mem_hull_right
        have htLo : ((0 : ℚ) : ℝ) ≤ θ - (((q + 1 : ℤ) : ℝ) / 4) := by
          dsimp [m4] at hθm; push_cast at hθm ⊢; linarith
        have htHi : θ - (((q + 1 : ℤ) : ℝ) / 4) ≤ ((I.hi - m4 : ℚ) : ℝ) := by
          dsimp [m4]; push_cast; linarith [hθ.2]
        exact rot_shift (q + 1) (sub_nonneg.mpr (le_of_not_ge h1)) le_rfl
          (by dsimp [m4, n4] at h2 ⊢; push_cast at h2 ⊢; linarith) htLo htHi
    · simp only [exp2PiIBox]
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
      have hexp : Complex.exp (2 * Real.pi * θ * Complex.I) =
          Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [ComplexRatBox.unitBox, RatInterval.unitInterval,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> push_cast
      · exact Real.neg_one_le_cos _
      · exact Real.cos_le_one _
      · exact Real.neg_one_le_sin _
      · exact Real.sin_le_one _

/-! ## Fixed-scale `Int` bridge (`Span` and `Rect`) for fast kernel `decide` -/

/-- Closed integer-scaled interval representing `[(lo : ℝ) / S, (hi : ℝ) / S]`. -/
structure Span where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

/-- Complex integer-scaled rectangle at scale `S`. -/
structure Rect where
  re : Span
  im : Span
  deriving Repr, DecidableEq

namespace Span

def has (S : ℕ+) (s : Span) (x : ℝ) : Prop :=
  (s.lo : ℝ) ≤ (S : ℝ) * x ∧ (S : ℝ) * x ≤ (s.hi : ℝ)

def plus (a b : Span) : Span :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

def neg (a : Span) : Span :=
  ⟨-a.hi, -a.lo⟩

def times (a b : Span) : Span :=
  let p := a.lo * b.lo
  let q := a.lo * b.hi
  let r := a.hi * b.lo
  let s := a.hi * b.hi
  ⟨min (min p q) (min r s), max (max p q) (max r s)⟩

def square (a : Span) : Span :=
  let near := max 0 (max a.lo (-a.hi))
  let far := max (-a.lo) a.hi
  ⟨near * near, far * far⟩

def misses (a : Span) (lo hi : ℤ) : Bool :=
  decide (a.hi < lo || hi < a.lo)

def contains (a : Span) (lo hi : ℤ) : Bool :=
  decide (a.lo ≤ hi && lo ≤ a.hi)

def toRatInterval (S : ℕ+) (s : Span) (hle : s.lo ≤ s.hi) : RatInterval :=
  ⟨(s.lo : ℚ) / (S : ℚ), (s.hi : ℚ) / (S : ℚ), by
    have hS : (0 : ℚ) < (S : ℚ) := by exact_mod_cast S.pos
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hS.le⟩

def ofRatIntervalFloorCeil (S : ℕ+) (I : RatInterval) : Span :=
  let a := S * I.lo
  let b := S * I.hi
  ⟨Int.ediv a.num (a.den : ℤ), Int.ediv b.num (b.den : ℤ) + 1⟩

theorem has_iff_toRatInterval (S : ℕ+) (s : Span) (hle : s.lo ≤ s.hi) (x : ℝ) :
    s.has S x ↔ (s.toRatInterval S hle).mem x := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S.pos
  simp only [has, toRatInterval, RatInterval.mem, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(div_le_iff₀ hS).mpr (by linarith), (le_div_iff₀ hS).mpr (by linarith)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [(div_le_iff₀ hS).mp h1], by linarith [(le_div_iff₀ hS).mp h2]⟩

theorem has_of_ratInterval {S : ℕ+} {I : RatInterval} {s : Span} {x : ℝ}
    (hx : I.mem x)
    (hlo : (s.lo : ℚ) ≤ (S : ℚ) * I.lo)
    (hhi : (S : ℚ) * I.hi ≤ (s.hi : ℚ)) :
    s.has S x := by
  have hS : (0 : ℝ) ≤ (S : ℝ) := by exact_mod_cast S.pos.le
  have hloR : (s.lo : ℝ) ≤ (S : ℝ) * (I.lo : ℝ) := by exact_mod_cast hlo
  have hhiR : (S : ℝ) * (I.hi : ℝ) ≤ (s.hi : ℝ) := by exact_mod_cast hhi
  exact ⟨le_trans hloR (mul_le_mul_of_nonneg_left hx.1 hS),
    le_trans (mul_le_mul_of_nonneg_left hx.2 hS) hhiR⟩

theorem plus_has {S : ℕ+} {a b : Span} {x y : ℝ} (hx : a.has S x) (hy : b.has S y) :
    (a.plus b).has S (x + y) := by
  simp only [has, plus, Int.cast_add, mul_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem neg_has {S : ℕ+} {a : Span} {x : ℝ} (hx : a.has S x) :
    a.neg.has S (-x) := by
  simp only [has, neg, Int.cast_neg, mul_neg]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private theorem lowerProdR {l u x k d : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (ha : d ≤ l * k) (hb : d ≤ u * k) : d ≤ x * k := by
  cases le_total (0 : ℝ) k with
  | inl hk => exact le_trans ha (mul_le_mul_of_nonneg_right hl hk)
  | inr hk => exact le_trans hb (mul_le_mul_of_nonpos_right hu hk)

private theorem upperProdR {l u x k d : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (ha : l * k ≤ d) (hb : u * k ≤ d) : x * k ≤ d := by
  cases le_total (0 : ℝ) k with
  | inl hk => exact le_trans (mul_le_mul_of_nonneg_right hu hk) hb
  | inr hk => exact le_trans (mul_le_mul_of_nonpos_right hl hk) ha

theorem times_has {S₁ S₂ : ℕ+} {a b : Span} {x y : ℝ}
    (hx : a.has S₁ x) (hy : b.has S₂ y) :
    (a.times b).has (S₁ * S₂) (x * y) := by
  have hmul : ((S₁ * S₂ : ℕ+) : ℝ) * (x * y) = ((S₁ : ℝ) * x) * ((S₂ : ℝ) * y) := by
    push_cast; ring
  rw [has, hmul]
  constructor
  · apply lowerProdR hx.1 hx.2 <;> rw [mul_comm _ ((S₂ : ℝ) * y)] <;> apply lowerProdR hy.1 hy.2
    all_goals
      rw [mul_comm]
      exact_mod_cast (by
        simp only [times]
        first
        | exact min_le_of_left_le (min_le_left _ _)
        | exact min_le_of_left_le (min_le_right _ _)
        | exact min_le_of_right_le (min_le_left _ _)
        | exact min_le_of_right_le (min_le_right _ _) :
        (times a b).lo ≤ _)
  · apply upperProdR hx.1 hx.2 <;> rw [mul_comm _ ((S₂ : ℝ) * y)] <;> apply upperProdR hy.1 hy.2
    all_goals
      rw [mul_comm]
      exact_mod_cast (by
        simp only [times]
        first
        | exact le_max_of_le_left (le_max_left _ _)
        | exact le_max_of_le_left (le_max_right _ _)
        | exact le_max_of_le_right (le_max_left _ _)
        | exact le_max_of_le_right (le_max_right _ _) :
        _ ≤ (times a b).hi)

theorem square_has {S : ℕ+} {a : Span} {x : ℝ} (hx : a.has S x) :
    a.square.has (S * S) (x * x) := by
  have hmul : ((S * S : ℕ+) : ℝ) * (x * x) = ((S : ℝ) * x) * ((S : ℝ) * x) := by
    push_cast; ring
  rw [has, hmul]
  let near : ℤ := max 0 (max a.lo (-a.hi))
  let far : ℤ := max (-a.lo) a.hi
  have hnear0 : (0 : ℝ) ≤ (near : ℝ) := by
    exact_mod_cast (le_max_left (0 : ℤ) (max a.lo (-a.hi)))
  have aux (t : ℝ) (h0 : 0 ≤ t) (h1 : (a.lo : ℝ) ≤ t) (h2 : -(a.hi : ℝ) ≤ t)
      (h3 : t ≤ (far : ℝ)) :
      ((near * near : ℤ) : ℝ) ≤ t * t ∧ t * t ≤ ((far * far : ℤ) : ℝ) := by
    have h4 : (near : ℝ) ≤ t := by
      dsimp [near]; push_cast; exact max_le h0 (max_le h1 h2)
    push_cast
    exact ⟨mul_self_le_mul_self hnear0 h4, mul_self_le_mul_self h0 h3⟩
  cases le_total (0 : ℝ) ((S : ℝ) * x) with
  | inl hx0 =>
    have hfar : (a.hi : ℝ) ≤ (far : ℝ) := by exact_mod_cast (le_max_right (-a.lo) a.hi)
    exact aux ((S : ℝ) * x) hx0 hx.1 (by linarith [hx.2]) (le_trans hx.2 hfar)
  | inr hx0 =>
    have hxneg : 0 ≤ -((S : ℝ) * x) := neg_nonneg.mpr hx0
    have hfar : -(a.lo : ℝ) ≤ (far : ℝ) := by exact_mod_cast (le_max_left (-a.lo) a.hi)
    have hsq : (-((S : ℝ) * x)) * (-((S : ℝ) * x)) = ((S : ℝ) * x) * ((S : ℝ) * x) := by ring
    rw [← hsq]
    exact aux (-((S : ℝ) * x)) hxneg (by linarith [hx.1]) (neg_le_neg hx.2)
      (le_trans (neg_le_neg hx.1) hfar)

theorem misses_sound {S : ℕ+} {s : Span} {lo hi : ℤ} {x : ℝ}
    (hm : s.misses lo hi = true) (hx : s.has S x) :
    ¬ ((lo : ℝ) ≤ (S : ℝ) * x ∧ (S : ℝ) * x ≤ (hi : ℝ)) := by
  simp only [misses, decide_eq_true_eq, Bool.or_eq_true] at hm
  rintro ⟨hlo, hhi⟩
  cases hm with
  | inl h =>
    have h' : (s.hi : ℝ) < (lo : ℝ) := by exact_mod_cast h
    linarith [hx.2]
  | inr h =>
    have h' : (hi : ℝ) < (s.lo : ℝ) := by exact_mod_cast h
    linarith [hx.1]

theorem misses_point_sound {S : ℕ+} {s : Span} {k : ℤ} {x : ℝ}
    (hm : s.misses k k = true) (hx : s.has S x) :
    (S : ℝ) * x ≠ (k : ℝ) := by
  intro hEq
  exact misses_sound hm hx ⟨le_of_eq hEq.symm, le_of_eq hEq⟩

end Span

namespace Rect

def has (S : ℕ+) (r : Rect) (z : ℂ) : Prop :=
  r.re.has S z.re ∧ r.im.has S z.im

def plus (a b : Rect) : Rect :=
  ⟨a.re.plus b.re, a.im.plus b.im⟩

def neg (a : Rect) : Rect :=
  ⟨a.re.neg, a.im.neg⟩

def conjugate (a : Rect) : Rect :=
  ⟨a.re, a.im.neg⟩

def times (a b : Rect) : Rect :=
  ⟨(a.re.times b.re).plus (a.im.times b.im).neg,
   (a.re.times b.im).plus (a.im.times b.re)⟩

def normSq (a : Rect) : Span :=
  a.re.square.plus a.im.square

theorem has_of_complexRatBox {S : ℕ+} {B : ComplexRatBox} {r : Rect} {z : ℂ}
    (hz : B.mem z)
    (hReLo : (r.re.lo : ℚ) ≤ (S : ℚ) * B.re.lo) (hReHi : (S : ℚ) * B.re.hi ≤ (r.re.hi : ℚ))
    (hImLo : (r.im.lo : ℚ) ≤ (S : ℚ) * B.im.lo) (hImHi : (S : ℚ) * B.im.hi ≤ (r.im.hi : ℚ)) :
    r.has S z :=
  ⟨Span.has_of_ratInterval hz.1 hReLo hReHi, Span.has_of_ratInterval hz.2 hImLo hImHi⟩

theorem plus_has {S : ℕ+} {a b : Rect} {z w : ℂ} (hz : a.has S z) (hw : b.has S w) :
    (a.plus b).has S (z + w) := by
  refine ⟨?_, ?_⟩
  · simpa [plus, Complex.add_re] using Span.plus_has hz.1 hw.1
  · simpa [plus, Complex.add_im] using Span.plus_has hz.2 hw.2

theorem neg_has {S : ℕ+} {a : Rect} {z : ℂ} (hz : a.has S z) :
    a.neg.has S (-z) := by
  refine ⟨?_, ?_⟩
  · simpa [neg, Complex.neg_re] using Span.neg_has hz.1
  · simpa [neg, Complex.neg_im] using Span.neg_has hz.2

theorem conjugate_has {S : ℕ+} {a : Rect} {z : ℂ} (hz : a.has S z) :
    a.conjugate.has S (star z) := by
  refine ⟨?_, ?_⟩
  · simpa [conjugate, Complex.conj_re] using hz.1
  · simpa [conjugate, Complex.conj_im] using Span.neg_has hz.2

theorem times_has {S₁ S₂ : ℕ+} {a b : Rect} {z w : ℂ} (hz : a.has S₁ z) (hw : b.has S₂ w) :
    (a.times b).has (S₁ * S₂) (z * w) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re, sub_eq_add_neg]
    exact Span.plus_has (Span.times_has hz.1 hw.1) (Span.neg_has (Span.times_has hz.2 hw.2))
  · rw [Complex.mul_im]
    exact Span.plus_has (Span.times_has hz.1 hw.2) (Span.times_has hz.2 hw.1)

theorem normSq_has {S : ℕ+} {a : Rect} {z : ℂ} (hz : a.has S z) :
    a.normSq.has (S * S) (Complex.normSq z) := by
  rw [Complex.normSq_apply]
  exact Span.plus_has (Span.square_has hz.1) (Span.square_has hz.2)

end Rect

end

end MUBN6Full

#print axioms MUBN6Full.RatInterval.mem_mul
#print axioms MUBN6Full.RatInterval.mem_sq
#print axioms MUBN6Full.ComplexRatBox.mem_dot
#print axioms MUBN6Full.strict_overlap_exclusion_unnorm
#print axioms MUBN6Full.strict_overlap_exclusion_norm
#print axioms MUBN6Full.piRat_mem
#print axioms MUBN6Full.cos_taylor_bound
#print axioms MUBN6Full.sin_taylor_bound
#print axioms MUBN6Full.exp2PiIBox_mem
#print axioms MUBN6Full.Span.times_has
#print axioms MUBN6Full.Span.square_has
#print axioms MUBN6Full.Rect.times_has
#print axioms MUBN6Full.Rect.normSq_has

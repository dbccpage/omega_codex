import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Defs
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Kronecker

noncomputable section
namespace FiniteCoverTheory.Isolation
open Set Real Filter

def ReadingData.word (B : ℕ) [NeZero B] (β : ℝ) : ReadingData := { ι := Unit, B := B, pos := NeZero.pos B, β := fun _ => β }

abbrev ReadingData.lead (B : ℕ) [NeZero B] : ReadingData := .word B B

def Push.times (B : ℕ) [NeZero B] (s : ℝ) : Push := { κ := Unit → Fin B, u := fun x => (x () : ℕ) * s }

@[simp] theorem ReadingData.cap_word (B : ℕ) [NeZero B] (β) : (word B β).cap = log B := by
  show (Fintype.card Unit : ℝ) * log B = _
  simp

@[simp] theorem Push.entropy_times (B : ℕ) [NeZero B] (s) : (times B s).entropy = log B := by
  show log (Fintype.card (Unit → Fin B)) = _
  simp

theorem ReadingData.tame_word {B n : ℕ} [NeZero B] {β : ℝ} (h : β ∈ Icc 1 (2 ^ (n / 4 : ℝ))) : (word B β).Tame n := fun _ => by
  show |β| ∈ _
  rw [abs_of_pos (by linarith [h.1])]
  exact ⟨(rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (by positivity))).trans h.1, h.2⟩

namespace Chars

theorem card_le_of_sub_le {s : Finset ℤ} {L : ℝ} (l : 0 ≤ L) (h : ∀ i ∈ s, ∀ j ∈ s, (i - j : ℝ) ≤ L) : s.card ≤ L + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | n
  · simp; linarith
  have a := Finset.card_le_card (show s ⊆ Finset.Icc (s.min' n) (s.max' n) from fun x m => Finset.mem_Icc.2 ⟨s.min'_le x m, s.le_max' x m⟩)
  have b := s.min'_le _ (s.max'_mem n)
  rw [Int.card_Icc] at a
  have : (s.card : ℝ) ≤ s.max' n - s.min' n + 1 := by exact_mod_cast (by omega : (s.card : ℤ) ≤ s.max' n - s.min' n + 1)
  linarith [h _ (s.max'_mem n) _ (s.min'_mem n)]

theorem ncard_floor_le {B : ℕ} [NeZero B] (N : ℕ) (a : ℝ) {h : ℝ} (z : h ≠ 0) (y : ZMod B) :
    {j : ℕ | j < N ∧ (⌊a + h * j⌋ : ZMod B) = y}.ncard ≤ (|h| * N / B + 2) * (|h|⁻¹ + 1) := by
  classical
  have b : (1 : ℝ) ≤ B := mod_cast NeZero.pos B
  let s := (Finset.range N).filter fun j : ℕ => (⌊a + h * j⌋ : ZMod B) = y
  let f (j : ℕ) := ⌊a + h * j⌋ / B
  have key : ∀ i ∈ s, ∀ j ∈ s, |B * (f i - f j : ℝ) - h * (i - j)| ≤ 1 := fun i p j q => by
    have e := (ZMod.intCast_eq_intCast_iff' _ _ _).1 ((Finset.mem_filter.1 p).2.trans (Finset.mem_filter.1 q).2.symm)
    have : (B * (f i - f j) : ℝ) = ⌊a + h * i⌋ - ⌊a + h * j⌋ := by
      norm_cast
      linarith [Int.emod_add_mul_ediv ⌊a + h * i⌋ B, Int.emod_add_mul_ediv ⌊a + h * j⌋ B]
    rw [this, abs_le]
    constructor <;> linarith [Int.floor_le (a + h * i), Int.floor_le (a + h * j), Int.lt_floor_add_one (a + h * i), Int.lt_floor_add_one (a + h * j)]
  have periods : (s.image f).card ≤ |h| * N / B + 1 + 1 := card_le_of_sub_le (by positivity) <| by
    simp only [Finset.forall_mem_image]
    intro i p j q
    have lt {i} (p : i ∈ s) : (i : ℝ) ≤ N := mod_cast (Finset.mem_range.1 (Finset.mem_filter.1 p).1).le
    have : h * (i - j) ≤ |h| * N := by
      grw [le_abs_self (h * _), abs_mul, abs_sub_le_of_nonneg_of_le i.cast_nonneg (lt p) j.cast_nonneg (lt q)]
    rw [div_add_one (by positivity), le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 (key i p j q)).2]
  have terms (k) : (s.filter (f · = k)).card ≤ |h|⁻¹ + 1 := by
    rw [← Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ))]
    refine card_le_of_sub_le (by positivity) ?_
    simp only [Finset.forall_mem_image]
    intro i p j q
    rw [Finset.mem_filter] at p q
    have := key i p.1 j q.1
    simp only [p.2, q.2, sub_self, mul_zero, zero_sub, abs_neg, abs_mul] at this
    push_cast
    exact (le_abs_self _).trans (by rwa [← one_div, le_div_iff₀' (by positivity)])
  rw [show {j : ℕ | j < N ∧ (⌊a + h * j⌋ : ZMod B) = y} = s by ext; simp [s], ncard_coe_finset, Finset.card_eq_sum_card_image f, Nat.cast_sum]
  grw [Finset.sum_le_sum fun k _ => terms k, Finset.sum_const, nsmul_eq_mul, periods]
  exact le_of_eq (by ring)

end Chars

theorem ReadingData.full_word {B n : ℕ} [NeZero B] {β η : ℝ} (h : β ∈ Icc (B : ℝ) (2 ^ (n / 4 : ℝ))) (l : 4 * 2 ^ (-(n / 2 : ℝ)) ≤ η) :
    (word B β).Full n η := fun x c m (y : Unit → ZMod B) => by
  have b : (0 : ℝ) < B := mod_cast NeZero.pos B
  have β0 := b.trans_le h.1
  have c0 : 0 < |c| := lt_of_lt_of_le (by positivity) m.1
  have n0 := n.cast_nonneg (α := ℝ)
  have k := Chars.ncard_floor_le (4 ^ n) (β * x) (h := β * c / 2 ^ n) (by have := abs_pos.1 c0; positivity) (y ())
  have e : |β * c / 2 ^ n| = β * |c| / 2 ^ n := by simp [abs_div, abs_mul, abs_of_pos β0]
  have small : β * |c| / 2 ^ n ≤ 2 ^ (-(n / 2 : ℝ)) := by
    grw [m.2, h.2, ← rpow_natCast, ← rpow_add two_pos, ← rpow_sub two_pos]
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have long : B / β / (|c| * 2 ^ n) ≤ 2 ^ (-(n / 2 : ℝ)) := by
    grw [(div_le_one β0).2 h.1, ← m.1, ← rpow_natCast, ← rpow_add two_pos, one_div, ← rpow_neg two_pos.le]
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  calc _ = _ := by
        congr 3 with j
        refine and_congr_right' (Iff.trans (b := ∀ l : Unit, (⌊β * (x + c * j / 2 ^ n)⌋ : ZMod B) = y l) funext_iff ?_)
        rw [Unique.forall_iff]; ring_nf
    _ ≤ _ := k
    _ = 4 ^ n * ((2 * (B / β / (|c| * 2 ^ n)) + 1) * (β * |c| / 2 ^ n + 1) / B) := by
      push_cast
      rw [e, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
      field_simp; ring
    _ ≤ _ := by
      rw [cap_word, exp_sub, exp_log b]
      grw [add_one_le_exp, add_one_le_exp, ← exp_add]
      gcongr
      linarith [rpow_pos_of_pos two_pos (-(n / 2 : ℝ))]

theorem ReadingData.isLong_lead {t n : ℕ} {Q : ℝ} (q : 1 ≤ Q) (l : Q * log n ≤ t) (h : 4 * t + 8 ≤ n) : (lead (2 ^ t)).IsLong n Q := by
  have h : (4 * t + 8 : ℝ) ≤ n := mod_cast h
  have t0 := t.cast_nonneg (α := ℝ)
  have a : 1 / 2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos two_pos]
  have b : 1 / 2 ≤ t / Q := a.trans ((log_le_log two_pos (by linarith)).trans ((le_div_iff₀' (by linarith)).2 l))
  refine .inr ⟨t, rfl, l, full_word ⟨le_rfl, ?_⟩ ?_⟩
  · push_cast
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  · rw [cap_word]; push_cast
    grw [log_pow, mul_div_right_comm, ← a, ← b, rpow_le_rpow_of_exponent_le one_le_two (show -(n / 2 : ℝ) ≤ -4 by linarith)]
    norm_num

theorem Push.isLong_times {t n : ℕ} {Q s : ℝ} (l : Q * log n ≤ t) (h : t < n) (small : |s| ≤ 4 ^ n) : (times (2 ^ t) s).IsLong n Q := by
  refine ⟨Unit, inferInstance, t, fun _ => s, ?_, l, h.le, by simp; omega, fun _ => small⟩
  unfold times long
  congr 1
  · exact Subsingleton.elim _ _
  · simp

namespace Chars
variable {ε δ η x y g s : ℝ} {B : ℕ} [NeZero B] {S : Set ℝ}

theorem near_mono (h : NearInt ε x) (l : ε ≤ δ) (e : x = y) : NearInt δ y := e ▸ h.imp fun _ k => k.trans l

theorem near_add (h : NearInt ε x) (k : NearInt δ y) : NearInt (ε + δ) (x + y) := by
  obtain ⟨⟨m, h⟩, n, k⟩ := And.intro h k
  exact ⟨m + n, by push_cast; grw [add_sub_add_comm, abs_add_le, h, k]⟩

theorem near_mul (h : NearInt ε x) (c : ℤ) : NearInt (|(c : ℝ)| * ε) (c * x) := by
  obtain ⟨m, h⟩ := h
  exact ⟨c * m, by push_cast; grw [← mul_sub, abs_mul, h]⟩

theorem near_sum {ι : Type} [Fintype ι] {x : ι → ℝ} {c : ι → ℤ} {M : ℝ} (h : ∀ i, NearInt ε (x i)) (l : ∀ i, |(c i : ℝ)| ≤ M) :
    NearInt (Fintype.card ι * (M * ε)) (∑ i, c i * x i) := by
  choose m h using h
  refine ⟨∑ i, c i * m i, ?_⟩
  push_cast
  have k (i) : |c i * x i - c i * m i| ≤ M * ε := by rw [← mul_sub, abs_mul]; exact mul_le_mul (l i) (h i) (abs_nonneg _) ((abs_nonneg _).trans (l i))
  grw [← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun i _ => k i]
  simp

theorem near_zero : NearInt 0 x ↔ ∃ m : ℤ, x = m := by simp [NearInt, sub_eq_zero]

theorem round_near {k : ℤ} (h : NearInt ε (x - k / B)) (l : B * ε < 1 / 2) : (round (B * x) : ZMod B) = k ∧ |B * x - round (B * x)| ≤ B * ε := by
  obtain ⟨m, h⟩ := h
  have b : (0 : ℝ) < B := mod_cast NeZero.pos B
  have n : |B * x - (k + B * m : ℤ)| ≤ B * ε := by
    grw [show B * x - (k + B * m : ℤ) = B * (x - k / B - m) by push_cast; field_simp; ring, abs_mul, h, abs_of_pos b]
  have : round (B * x) = k + B * m := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> linarith [abs_le.1 n]
  rw [this]
  exact ⟨by simp, n⟩

theorem silent_of_near (h : ∀ u ∈ S, NearInt ε (u * g)) (p : 0 ≤ ε) (l : B * ε < 1 / 2) (e : √(B * ε) ≤ η) : (ReadingData.lead B).Silent η S g := by
  have k (u) (m : u ∈ S) := round_near (B := B) (x := u * g) (k := 0) (by simpa using h u m) l
  refine ⟨⟨B * ε, by positivity, show (Fintype.card Unit : ℝ) * _ ≤ _ by simpa using e, fun u m _ => (k u m).2⟩,
    le_trans ?_ (one_le_exp ((sqrt_nonneg _).trans e))⟩
  rw [Nat.cast_le_one, ncard_le_one]
  rintro _ ⟨u, m, rfl⟩ _ ⟨v, n, rfl⟩
  exact funext fun _ => (k u m).1.trans (k v n).1.symm

theorem near_times (h : NearInt ε x) (k : Fin B) : NearInt (B * ε) ((k : ℕ) * x) := by
  have p : 0 ≤ ε := h.elim fun _ => (abs_nonneg _).trans
  refine near_mono (near_mul h (k : ℕ)) ?_ (by simp)
  gcongr; simp

theorem silent_times (h : NearInt ε (s * g)) (l : B * (B * ε) < 1 / 2) (e : √(B * (B * ε)) ≤ η) :
    (ReadingData.lead B).Silent η (range (Push.times B s).u) g := by
  have p : 0 ≤ ε := h.elim fun _ => (abs_nonneg _).trans
  refine silent_of_near ?_ (by positivity) l e
  rintro _ ⟨x, rfl⟩
  exact near_mono (near_times h (x ())) le_rfl (mul_assoc ..).symm

theorem audible_times (h : NearInt ε (s * g - (B : ℝ)⁻¹)) (l : B * (B * ε) < 1 / 2) (e : √(B * (B * ε)) ≤ η) :
    (ReadingData.lead B).Audible η (.times B s) g := by
  have p : 0 ≤ ε := h.elim fun _ => (abs_nonneg _).trans
  have k (x : Fin B) := round_near (B := B) (x := (x : ℕ) * s * g) (k := (x : ℕ)) (near_mono (near_times h x) le_rfl (by push_cast; ring)) l
  refine ⟨⟨B * (B * ε), by positivity, show (Fintype.card Unit : ℝ) * _ ≤ _ by simpa using e, ?_⟩, fun (x y : Unit → Fin B) q => funext fun _ => Fin.ext ?_⟩
  · rintro _ ⟨x, rfl⟩ _
    exact (k (x ())).2
  · have := (k (x ())).1.symm.trans ((congrFun q ()).trans (k (y ())).1)
    simpa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt] using this

theorem silent_of_fraction {d : ℕ} (p : 0 < d) (h : ∀ u ∈ S, NearInt (B : ℝ)⁻¹ (u * (d * g))) (l : 2 + log d ≤ η) : (ReadingData.lead B).Silent η S g := by
  have b : (0 : ℝ) < B := mod_cast NeZero.pos B
  have d1 : (1 : ℝ) ≤ d := mod_cast p
  refine ⟨⟨1, zero_le_one, show (Fintype.card Unit : ℝ) * _ ≤ _ by simp; linarith [log_nonneg d1], fun u _ _ => (abs_sub_round _).trans (by norm_num)⟩, ?_⟩
  show ((fun u (_ : Unit) => (round (B * (u * g)) : ZMod B)) '' S).ncard ≤ exp η
  let F := Finset.Ico (0 : ℤ) d ×ˢ Finset.Icc (-2 : ℤ) 2
  have sub : (fun u (_ : Unit) => (round (B * (u * g)) : ZMod B)) '' S ⊆ (fun (x : ℤ × ℤ) _ => ((round (B * x.1 / d : ℝ) + x.2 : ℤ) : ZMod B)) '' F := by
    rintro _ ⟨u, m, rfl⟩
    obtain ⟨m, h⟩ := h u m
    obtain ⟨q, r, r0, r1, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < d ∧ m = r + d * q :=
      ⟨m / d, m % d, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), (Int.emod_add_mul_ediv ..).symm⟩
    have n : |B * (u * g) - B * r / d - B * q| ≤ 1 := by
      grw [show B * (u * g) - B * r / d - B * q = B * (u * (d * g) - (r + d * q : ℤ)) / d by push_cast; field_simp; ring,
        abs_div, abs_mul, h, Nat.abs_cast, Nat.abs_cast, ← d1]
      simp [b.ne']
    refine ⟨(r, round (B * (u * g)) - round (B * r / d : ℝ) - B * q), ?_, by ext; simp⟩
    refine Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨r0, r1⟩, Finset.mem_Icc.2 ?_⟩
    constructor <;> rify <;> linarith [abs_le.1 n, abs_le.1 (abs_sub_round (B * (u * g))), abs_le.1 (abs_sub_round (B * r / d : ℝ))]
  have five : (5 : ℝ) ≤ exp 2 := by linarith [quadratic_le_exp_of_nonneg (x := 2) two_pos.le]
  grw [ncard_le_ncard sub, ncard_image_le F.finite_toSet, ncard_coe_finset, ← l, exp_add, exp_log (by positivity), ← five]
  simp [F, mul_comm]

theorem times_small {X : ℝ} {n : ℕ} (h : |s| ≤ exp X) (l : 4 * (log B + X) ≤ n) : |s| ≤ 4 ^ n ∧ ∀ x, |(Push.times B s).u x| ≤ 2 ^ (n / 2 : ℝ) := by
  have b : (1 : ℝ) ≤ B := mod_cast NeZero.pos B
  have n0 := n.cast_nonneg (α := ℝ)
  have k : B * |s| ≤ 2 ^ (n / 2 : ℝ) := by
    grw [h, ← exp_log (show (0 : ℝ) < B by linarith), ← exp_add, rpow_def_of_pos two_pos, exp_le_exp]
    nlinarith [one_sub_inv_le_log_of_pos two_pos]
  refine ⟨?_, fun (x : Unit → Fin B) => le_trans ?_ k⟩
  · grw [le_mul_of_one_le_left (abs_nonneg s) b, k, rpow_le_rpow_of_exponent_le one_le_two (half_le_self n0), rpow_natCast]
    gcongr; norm_num
  · show |(x () : ℕ) * s| ≤ _
    rw [abs_mul]; gcongr; simp

end Chars
end FiniteCoverTheory.Isolation

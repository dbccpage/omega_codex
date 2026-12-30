import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.OrderedField

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Index
open Filter

variable {I : Index} {f g h : I → ℝ} {a b : I.K} {J : I → Sort*}

@[reducible] def withUnit (I : Index) (U : I → ℝ) (one_le : ∀ i, 1 ≤ U i) (tendsto : Tendsto U I.𝒰 atTop) : Index :=
  ⟨I, I.𝒰, U, one_le, tendsto⟩

instance instNonempty : Nonempty Index := ⟨ℕ, hyperfilter ℕ, fun n => n + 1, fun n => by simp,
  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).mono_left Nat.hyperfilter_le_atTop⟩

theorem Tame.of_le (t : I.Tame g) (le : ∀ᶠ i in I.𝒰, |f i| ≤ g i) : I.Tame f :=
  t.mono (le.mono fun _ h => h.trans (le_abs_self _))

theorem Tame.abs (s : I.Tame f) : I.Tame fun i => |f i| := s.mono (by simp)
theorem Tame.sub (s : I.Tame f) (t : I.Tame g) : I.Tame fun i => f i - g i := (s.is.sub t.is).tame
theorem Tame.pow (s : I.Tame f) (n : ℕ) : I.Tame fun i => f i ^ n := (s.is.pow n).tame

theorem Tame.max (s : I.Tame f) (t : I.Tame g) : I.Tame fun i => max (f i) (g i) :=
  (s.abs.add t.abs).of_le <| .of_forall fun _ => abs_max_le_max_abs_abs.trans (by simp)

theorem Tame.min (s : I.Tame f) (t : I.Tame g) : I.Tame fun i => min (f i) (g i) :=
  (s.abs.add t.abs).of_le <| .of_forall fun _ => abs_min_le_max_abs_abs.trans (by simp)

theorem Tame.floor (s : I.Tame f) : I.Tame fun i => ⌊f i⌋₊ := s.mono <| .of_forall fun i => by
  simpa using (Nat.cast_le.2 (Nat.floor_mono (le_abs_self (f i)))).trans (Nat.floor_le (abs_nonneg _))

theorem Tame.ceil (s : I.Tame f) : I.Tame fun i => ⌈f i⌉₊ := (s.floor.add (I.tame_const 1)).of_le <|
  .of_forall fun i => by rw [Nat.abs_cast]; exact_mod_cast Nat.ceil_le_floor_add_one _

theorem tame_log_U (I : Index) : I.Tame fun i => Real.log (I.U i) := fun c hc => by
  filter_upwards [I.tendsto.eventually (isLittleO_log_rpow_atTop hc).eventuallyLE] with i h
  simpa [abs_of_pos (Real.rpow_pos_of_pos (I.U_pos i) c)] using h

theorem not_tame_rpow (I : Index) {c : ℝ} (hc : 0 < c) : ¬I.Tame fun i => I.U i ^ c := fun h => by
  obtain ⟨i, a, b⟩ := ((h _ (half_pos hc)).and (I.tendsto.eventually_gt_atTop 1)).exists
  exact (le_of_abs_le a).not_gt (Real.rpow_lt_rpow_of_exponent_lt b (half_lt_self hc))

theorem Tiny.of_le (t : I.Tiny g) (le : ∀ᶠ i in I.𝒰, |f i| ≤ g i) : I.Tiny f :=
  t.mono (le.mono fun _ h => h.trans (le_abs_self _))

theorem Tiny.abs (s : I.Tiny f) : I.Tiny fun i => |f i| := s.mono (by simp)
theorem Tiny.neg (s : I.Tiny f) : I.Tiny fun i => -f i := s.mono (by simp)
theorem Tiny.sub (s : I.Tiny f) (t : I.Tiny g) : I.Tiny fun i => f i - g i := s.add t.neg

theorem Tiny.mul_tame (s : I.Tiny f) (t : I.Tame g) : I.Tiny fun i => f i * g i := by
  simpa only [mul_comm] using t.mul_tiny s

theorem Tiny.sqrt (s : I.Tiny f) : I.Tiny fun i => √(f i) := by
  obtain ⟨c, hc, k⟩ := s
  refine ⟨_, half_pos hc, k.mono fun i k => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff, ← Real.rpow_mul_natCast (I.U_pos i).le]
  exact ⟨Real.rpow_nonneg (I.U_pos i).le _, by simpa using le_of_abs_le k⟩

theorem Tiny.of_sq (s : I.Tiny fun i => f i ^ 2) : I.Tiny f := s.sqrt.mono (by simp [Real.sqrt_sq_eq_abs])

theorem tiny_rpow (I : Index) {c : ℝ} (hc : 0 < c) : I.Tiny fun i => I.U i ^ (-c) :=
  ⟨c, hc, .of_forall fun i => (abs_of_pos (Real.rpow_pos_of_pos (I.U_pos i) _)).le⟩

theorem Tame.div_U (s : I.Tame f) : I.Tiny fun i => f i / I.U i := by
  simpa [Real.rpow_neg_one, div_eq_mul_inv] using s.mul_tiny (I.tiny_rpow one_pos)

theorem Tiny.eventually_lt (s : I.Tiny f) {c : ℝ} (hc : 0 < c) : ∀ᶠ i in I.𝒰, |f i| < c :=
  s.abs.tendsto.eventually_lt_const hc

theorem Tame.lt_U (s : I.Tame f) : ∀ᶠ i in I.𝒰, |f i| < I.U i :=
  (s.abs.div_U.tendsto.eventually_lt_const one_pos).mono fun i => (div_lt_one (I.U_pos i)).1

private theorem exists_near_min {α : Sort*} [Nonempty α] (P : α → Prop) (φ : α → ℝ) :
    ∃ x, ∀ y, P y → P x ∧ |φ x| ≤ |φ y| + 1 := by
  by_cases! h : ∀ y, ¬P y
  · exact ⟨Classical.ofNonempty, fun y k => (h y k).elim⟩
  obtain ⟨y, hy⟩ := h
  obtain ⟨_, ⟨x, hx, rfl⟩, m⟩ := wellFounded_lt.has_min {n : ℕ | ∃ x, P x ∧ ⌊|φ x|⌋₊ = n} ⟨_, y, hy, rfl⟩
  refine ⟨x, fun y k => ⟨hx, ?_⟩⟩
  linarith [Nat.lt_floor_add_one |φ x|, Nat.floor_le (abs_nonneg (φ y)), Nat.cast_le (α := ℝ) |>.2 (not_lt.1 (m _ ⟨y, k, rfl⟩))]

theorem eventually_forall [∀ i, Nonempty (J i)] {Q : ∀ i, J i → Prop} :
    (∀ᶠ i in I.𝒰, ∀ x, Q i x) ↔ ∀ x : ∀ i, J i, ∀ᶠ i in I.𝒰, Q i (x i) :=
  ⟨fun h _ => h.mono fun _ k => k _, fun h => (h fun i => Classical.epsilon (¬Q i ·)).mono fun i k x =>
    by_contra fun n => Classical.epsilon_spec (p := (¬Q i ·)) ⟨x, n⟩ k⟩

theorem eventually_exists [∀ i, Nonempty (J i)] {Q : ∀ i, J i → Prop} :
    (∀ᶠ i in I.𝒰, ∃ x, Q i x) ↔ ∃ x : ∀ i, J i, ∀ᶠ i in I.𝒰, Q i (x i) :=
  ⟨fun h => ⟨fun i => Classical.epsilon (Q i), h.mono fun _ => Classical.epsilon_spec⟩, fun ⟨_, h⟩ => h.mono fun _ k => ⟨_, k⟩⟩

theorem overspill [∀ i, Nonempty (J i)] {φ : ∀ i, J i → ℝ} {Q : ∀ i, J i → Prop}
    (h : ∀ x : ∀ i, J i, (I.Tame fun i => φ i (x i)) → ∀ᶠ i in I.𝒰, Q i (x i)) :
    ∃ c > (0 : ℝ), ∀ᶠ i in I.𝒰, ∀ x, |φ i x| ≤ I.U i ^ c → Q i x := by
  choose x m using fun i => exists_near_min (¬Q i ·) (φ i)
  by_contra n
  have bad {c : ℝ} (hc : 0 < c) : ∀ᶠ i in I.𝒰, ¬Q i (x i) ∧ |φ i (x i)| ≤ I.U i ^ c + 1 := by
    filter_upwards [Ultrafilter.eventually_not.2 fun k => n ⟨c, hc, k⟩] with i k
    push Not at k
    obtain ⟨y, a, b⟩ := k
    exact ⟨(m i y b).1, by linarith [(m i y b).2]⟩
  have : I.Tame fun i => φ i (x i) / 2 := fun c hc => (bad hc).mono fun i k => by
    rw [abs_div, abs_two]
    linarith [k.2, Real.one_le_rpow (I.one_le i) hc.le]
  obtain ⟨i, a, b⟩ := ((h x (by simpa using this.mul (I.tame_const 2))).and (bad one_pos)).exists
  exact b.1 a

theorem overspill_tiny [∀ i, Nonempty (J i)] {φ e : ∀ i, J i → ℝ}
    (h : ∀ x : ∀ i, J i, (I.Tame fun i => φ i (x i)) → I.Tiny fun i => e i (x i)) :
    ∃ c > (0 : ℝ), ∀ᶠ i in I.𝒰, ∀ x, |φ i x| ≤ I.U i ^ c → |e i x| ≤ I.U i ^ (-c) := by
  have (i : I) : Nonempty (J i ×' ℝ) := ⟨Classical.ofNonempty, 0⟩
  obtain ⟨c, hc, k⟩ := overspill (J := fun i => J i ×' ℝ) (φ := fun i x => max |φ i x.1| |x.2|)
    (Q := fun i x => |x.2 * e i x.1| < 1) fun x t =>
      ((t.of_le (by simp)).mul_tiny (h _ (t.of_le (by simp)))).eventually_lt one_pos
  refine ⟨c, hc, k.mono fun i k x le => ?_⟩
  have pos := Real.rpow_pos_of_pos (I.U_pos i) c
  have := k ⟨x, I.U i ^ c⟩ (by simp [abs_of_pos pos, le])
  rw [abs_mul, abs_of_pos pos] at this
  rw [Real.rpow_neg (I.U_pos i).le, ← one_div, le_div_iff₀' pos]
  exact this.le

theorem tiny_uniform [∀ i, Nonempty (J i)] {e : ∀ i, J i → ℝ} (h : ∀ x : ∀ i, J i, I.Tiny fun i => e i (x i)) :
    ∃ t, I.Tiny t ∧ (∀ i, 0 < t i) ∧ ∀ᶠ i in I.𝒰, ∀ x, |e i x| ≤ t i := by
  obtain ⟨c, hc, k⟩ := overspill_tiny (φ := fun _ _ => 0) fun x _ => h x
  exact ⟨_, I.tiny_rpow hc, fun i => Real.rpow_pos_of_pos (I.U_pos i) _,
    k.mono fun i k x => k x (by simpa using Real.rpow_nonneg (I.U_pos i).le c)⟩

theorem tame_uniform [∀ i, Nonempty (J i)] {e : ∀ i, J i → ℝ} (h : ∀ x : ∀ i, J i, I.Tame fun i => e i (x i)) :
    ∃ t, I.Tame t ∧ (∀ i, 1 ≤ t i) ∧ ∀ᶠ i in I.𝒰, ∀ x, |e i x| ≤ t i := by
  choose x m using fun i => exists_near_min (fun _ => True) fun x => max (I.U i - |e i x|) 0
  have t := (h x).abs.add (I.tame_const 1)
  refine ⟨_, t, by simp, t.lt_U.mono fun i lt y => ?_⟩
  have := (m i y trivial).2
  simp only [fun a : ℝ => abs_of_nonneg (le_max_right a 0)] at this
  have := lt_of_abs_lt lt
  grind

theorem tiny_iff : I.Tiny f ↔ ∀ t, I.Tame t → (∀ i, 1 ≤ t i) → ∀ᶠ i in I.𝒰, t i * |f i| ≤ 1 := by
  refine ⟨fun h t k _ => ((k.mul_tiny h.abs).tendsto.eventually_le_const one_pos), fun h => by_contra fun n => ?_⟩
  obtain ⟨i, a, b⟩ := ((h _ ((tame_inv n).abs.add (I.tame_const 1)) (by simp)).and (lt_of_not_tiny n one_pos)).exists
  have pos := (Real.rpow_pos_of_pos (I.U_pos i) _).trans b
  rw [add_mul, abs_inv, inv_mul_cancel₀ pos.ne'] at a
  linarith

theorem IsTameRepresentative.of_near (s : I.IsTameRepresentative f a) (t : I.Tiny h) (le : ∀ᶠ i in I.𝒰, |g i - f i| ≤ h i) : I.IsTameRepresentative g a := by
  simpa using s.add (is_zero_iff.2 (t.of_le le))

theorem IsTameRepresentative.squeeze (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative h a) (le : ∀ᶠ i in I.𝒰, f i ≤ g i ∧ g i ≤ h i) : I.IsTameRepresentative g a :=
  s.of_near (t.tiny_sub s) (le.mono fun i k => abs_le.2 ⟨by linarith, by linarith⟩)

theorem IsTameRepresentative.max (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative g b) : I.IsTameRepresentative (fun i => max (f i) (g i)) (max a b) := by
  have m := (s.tame.max t.tame).is
  refine ⟨m.tame, le_antisymm ?_ (max_le (s.le m (by simp)) (t.le m (by simp)))⟩
  exact le_max_iff.2 <| (Ultrafilter.eventually_or.1 (.of_forall fun i => le_max_iff.1 le_rfl)).imp (m.le s) (m.le t)

theorem IsTameRepresentative.min (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative g b) : I.IsTameRepresentative (fun i => min (f i) (g i)) (min a b) := by
  simpa only [max_neg_neg, neg_neg] using (s.neg.max t.neg).neg

theorem IsTameRepresentative.abs (s : I.IsTameRepresentative f a) : I.IsTameRepresentative (fun i => |f i|) |a| := s.max s.neg

theorem IsTameRepresentative.le_iff (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative g b) :
    a ≤ b ↔ ∃ e, I.Tiny e ∧ (∀ i, 0 < e i) ∧ ∀ i, f i ≤ g i + e i := by
  refine ⟨fun h => ?_, fun ⟨e, k, _, le⟩ => by simpa using s.le (t.add (is_zero_iff.2 k)) (.of_forall le)⟩
  have pos (i) := one_div_pos.2 (I.U_pos i)
  exact ⟨_, ((max_eq_right h ▸ s.max t).tiny_sub t).add (I.tame_const 1).div_U,
    fun i => by linarith [pos i, le_max_right (f i) (g i)], fun i => by linarith [pos i, le_max_left (f i) (g i)]⟩

theorem IsTameRepresentative.le_of_near (s : I.IsTameRepresentative f a) (t : I.IsTameRepresentative g b) (e : I.Tiny h) (le : ∀ᶠ i in I.𝒰, f i ≤ g i + h i) : a ≤ b := by
  simpa using s.le (t.add (is_zero_iff.2 e)) le

theorem IsTameRepresentative.floor_div (s : I.IsTameRepresentative f a) (h : 0 ≤ a) : I.IsTameRepresentative (fun i => ⌊f i * I.U i⌋₊ / I.U i) a := by
  refine (max_eq_left h ▸ s.max I.is_zero).of_near (I.tame_const 1).div_U (.of_forall fun i => ?_)
  have U := I.U_pos i
  rcases le_total (f i) 0 with k | k
  · simp [k, Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg k U.le), U.le]
  · rw [max_eq_left k, div_sub' U.ne', abs_div, abs_of_pos U, mul_comm (I.U i)]
    exact div_le_div_of_nonneg_right (Nat.abs_floor_sub_le (by positivity)) U.le

def real (I : Index) : ℝ →+* I.K where
  toFun r := I.st fun _ => r
  map_one' := I.is_one.eq
  map_zero' := I.is_zero.eq
  map_add' r s := ((I.tame_const r).is.add (I.tame_const s).is).eq
  map_mul' r s := ((I.tame_const r).is.mul (I.tame_const s).is).eq

theorem is_const (I : Index) (r : ℝ) : I.IsTameRepresentative (fun _ => r) (I.real r) := (I.tame_const r).is
theorem isTameRepresentative_logU (I : Index) : I.IsTameRepresentative (fun i => Real.log (I.U i)) I.logU := I.tame_log_U.is

@[simp] theorem real_le {r s : ℝ} : I.real r ≤ I.real s ↔ r ≤ s :=
  ⟨fun h => not_lt.1 fun k => k.ne (I.real.injective (((I.is_const s).le (I.is_const r) (.of_forall fun _ => k.le)).antisymm h)),
    fun h => (I.is_const r).le (I.is_const s) (.of_forall fun _ => h)⟩

@[simp] theorem real_lt {r s : ℝ} : I.real r < I.real s ↔ r < s := lt_iff_lt_of_le_iff_le real_le

@[simp] theorem real_pos {r : ℝ} : 0 < I.real r ↔ 0 < r := by rw [← map_zero I.real, real_lt]

theorem logU_pos (I : Index) : 0 < I.logU :=
  one_pos.trans_le (I.is_one.le I.isTameRepresentative_logU ((Real.tendsto_log_atTop.comp I.tendsto).eventually_ge_atTop 1))

namespace K

private theorem coe_out (a : I.K) : (a.out : Germ (I.𝒰 : Filter I) ℝ) = I.exists_section.choose a := Quotient.out_eq _

theorem out_of_nat {n : I → ℕ} (s : I.IsTameRepresentative (fun i => n i) a) : ∀ᶠ i in I.𝒰, a.out i = n i :=
  Germ.coe_eq.1 ((coe_out a).trans (I.exists_section.choose_spec.2 a n s))

theorem out_zero (I : Index) : ∀ᶠ i in I.𝒰, (0 : I.K).out i = 0 := by simpa using out_of_nat (I.is_natCast 0)
theorem out_one (I : Index) : ∀ᶠ i in I.𝒰, (1 : I.K).out i = 1 := by simpa using out_of_nat (I.is_natCast 1)
theorem out_natCast (I : Index) (n : ℕ) : ∀ᶠ i in I.𝒰, (n : I.K).out i = n := out_of_nat (I.is_natCast n)

theorem out_add (a b : I.K) : ∀ᶠ i in I.𝒰, (a + b).out i = a.out i + b.out i :=
  (Germ.coe_eq (g := a.out + b.out)).1 (by simp only [Germ.coe_add, coe_out, map_add])

theorem out_sub (a b : I.K) : ∀ᶠ i in I.𝒰, (a - b).out i = a.out i - b.out i :=
  (Germ.coe_eq (g := a.out - b.out)).1 (by simp only [Germ.coe_sub, coe_out, map_sub])

theorem out_mul (a b : I.K) : ∀ᶠ i in I.𝒰, (a * b).out i = a.out i * b.out i :=
  (Germ.coe_eq (g := a.out * b.out)).1 (by simp only [Germ.coe_mul, coe_out, map_mul])

theorem out_div (a b : I.K) : ∀ᶠ i in I.𝒰, (a / b).out i = a.out i / b.out i :=
  (Germ.coe_eq (g := a.out / b.out)).1 (by simp only [Germ.coe_div, coe_out, map_div₀])

theorem out_neg (a : I.K) : ∀ᶠ i in I.𝒰, (-a).out i = -a.out i :=
  (Germ.coe_eq (g := -a.out)).1 (by simp only [Germ.coe_neg, coe_out, map_neg])

theorem out_inv (a : I.K) : ∀ᶠ i in I.𝒰, a⁻¹.out i = (a.out i)⁻¹ :=
  (Germ.coe_eq (g := a.out⁻¹)).1 (by simp only [Germ.coe_inv, coe_out, map_inv₀])

theorem le_iff_out : a ≤ b ↔ ∀ᶠ i in I.𝒰, a.out i ≤ b.out i :=
  ⟨fun h => h.eq_or_lt.elim (fun e => by simp [e]) fun k => (a.is_out.eventually_lt b.is_out k).mono fun _ => le_of_lt,
    a.is_out.le b.is_out⟩

theorem lt_iff_out : a < b ↔ ∀ᶠ i in I.𝒰, a.out i < b.out i := by
  simp only [← not_le, le_iff_out, Ultrafilter.eventually_not]

theorem out_pos (h : 0 < a) : ∀ᶠ i in I.𝒰, 0 < a.out i := a.is_out.eventually_pos h

theorem out_nonneg (h : 0 ≤ a) : ∀ᶠ i in I.𝒰, 0 ≤ a.out i :=
  ((le_iff_out.1 h).and (out_zero I)).mono fun _ k => k.2 ▸ k.1

theorem is_log (a : I.K) : I.IsTameRepresentative (fun i => Real.log (a.out i)) a.log := by
  refine ((a.is_out.tame.abs.add a⁻¹.is_out.tame.abs).of_le (a.out_inv.mono fun i e => ?_)).is
  have k (x : ℝ) : Real.log x ≤ |x| := Real.log_abs x ▸ Real.log_le_self (abs_nonneg x)
  rw [e, abs_le]
  constructor <;> linarith [k (a.out i), k (a.out i)⁻¹, Real.log_inv (a.out i), abs_nonneg (a.out i), abs_nonneg (a.out i)⁻¹]

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.IsTameRepresentative.log (s : I.IsTameRepresentative f a) (h : 0 < a) : I.IsTameRepresentative (fun i => Real.log (f i)) a.log := by
  have lo := a.is_log.sub ((a.is_out.div s h.ne').sub I.is_one)
  have hi := a.is_log.add ((s.div a.is_out h.ne').sub I.is_one)
  simp only [div_self h.ne', sub_self, sub_zero, add_zero] at lo hi
  refine lo.squeeze hi ?_
  filter_upwards [s.eventually_pos h, out_pos h] with i p q
  constructor <;> linarith [Real.log_le_sub_one_of_pos (div_pos p q), Real.log_le_sub_one_of_pos (div_pos q p),
    Real.log_div p.ne' q.ne', Real.log_div q.ne' p.ne']

@[simp] theorem log_zero : (0 : I.K).log = 0 := (is_log 0).unique I.is_zero ((out_zero I).mono fun _ e => by simp [e])
@[simp] theorem log_one : (1 : I.K).log = 0 := (I.is_one.log one_pos).unique I.is_zero (by simp)

theorem log_mul (ha : 0 < a) (hb : 0 < b) : (a * b).log = a.log + b.log :=
  ((a.is_out.mul b.is_out).log (mul_pos ha hb)).unique (a.is_log.add b.is_log) <|
    ((out_pos ha).and (out_pos hb)).mono fun _ h => Real.log_mul h.1.ne' h.2.ne'

@[simp] theorem log_inv (a : I.K) : a⁻¹.log = -a.log := a⁻¹.is_log.unique a.is_log.neg (a.out_inv.mono fun _ e => by simp [e])

theorem log_div (ha : 0 < a) (hb : 0 < b) : (a / b).log = a.log - b.log := by
  rw [div_eq_mul_inv, log_mul ha (inv_pos.2 hb), log_inv, sub_eq_add_neg]

theorem log_pow (ha : 0 < a) (n : ℕ) : (a ^ n).log = n * a.log :=
  ((a.is_out.pow n).log (pow_pos ha n)).unique ((I.is_natCast n).mul a.is_log) (by simp)

theorem log_le_sub_one (ha : 0 < a) : a.log ≤ a - 1 :=
  a.is_log.le (a.is_out.sub I.is_one) ((out_pos ha).mono fun _ => Real.log_le_sub_one_of_pos)

theorem one_sub_inv_le_log (ha : 0 < a) : 1 - a⁻¹ ≤ a.log := by linarith [log_le_sub_one (inv_pos.2 ha), a.log_inv]
theorem log_pos (ha : 1 < a) : 0 < a.log := by linarith [one_sub_inv_le_log (one_pos.trans ha), inv_lt_one_of_one_lt₀ ha]

@[gcongr] theorem log_lt_log (ha : 0 < a) (h : a < b) : a.log < b.log := by
  linarith [log_pos ((one_lt_div ha).2 h), log_div (ha.trans h) ha]

@[gcongr] theorem log_le_log (ha : 0 < a) (h : a ≤ b) : a.log ≤ b.log :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun k => (log_lt_log ha k).le

theorem log_le_log_iff (ha : 0 < a) (hb : 0 < b) : a.log ≤ b.log ↔ a ≤ b :=
  ⟨le_imp_le_of_lt_imp_lt (log_lt_log hb), log_le_log ha⟩

theorem log_nonneg (ha : 1 ≤ a) : 0 ≤ a.log := log_one (I := I) ▸ log_le_log one_pos ha
theorem log_nonpos (ha : 0 < a) (h : a ≤ 1) : a.log ≤ 0 := log_one (I := I) ▸ log_le_log ha h

theorem mul_log_le_logU (a : I.K) (n : ℕ) : n * |a.log| ≤ I.logU := by
  have k (a : I.K) : n * a.log ≤ I.logU := ((I.is_natCast n).mul a.is_log).le I.isTameRepresentative_logU <|
    (a.is_out.tame.pow n).lt_U.mono fun i h => by
      rw [← Real.log_pow, ← Real.log_abs]
      rcases (abs_nonneg (a.out i ^ n)).eq_or_lt with e | p
      · rw [← e, Real.log_zero]; exact Real.log_nonneg (I.one_le i)
      · exact Real.log_le_log p h.le
  rcases abs_choice a.log with e | e <;> rw [e]
  exacts [k a, a.log_inv ▸ k a⁻¹]

def exp (a : I.K) : I.K := I.st fun i => Real.exp (a.out i)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.IsTameRepresentative.exp (s : I.IsTameRepresentative f a) (h : ∀ n : ℕ, n * a ≤ I.logU) : I.IsTameRepresentative (fun i => Real.exp (f i)) a.exp := by
  have t : I.Tame fun i => Real.exp (a.out i) := fun c hc => by
    obtain ⟨n, hn⟩ := exists_lt_nsmul hc 1
    have k : 1 < n * I.real c := by simpa using real_lt (I := I) |>.2 hn
    have lt : a < I.logU * I.real c := lt_of_mul_lt_mul_left (by nlinarith [h n, I.logU_pos]) n.cast_nonneg
    filter_upwards [a.is_out.eventually_lt (I.isTameRepresentative_logU.mul (I.is_const c)) lt] with i k
    simpa [Real.rpow_def_of_pos (I.U_pos i)] using k.le
  have d := s.tiny_sub a.is_out
  have := t.is.mul (I.is_one.of_near ((I.tame_const 2).mul_tiny d.abs)
    ((d.eventually_lt one_pos).mono fun _ k => Real.abs_exp_sub_one_le k.le))
  simpa [← Real.exp_add, K.exp] using this

theorem is_exp (h : ∀ n : ℕ, n * |a| ≤ I.logU) : I.IsTameRepresentative (fun i => Real.exp (a.out i)) a.exp :=
  a.is_out.exp fun n => (mul_le_mul_of_nonneg_left (le_abs_self a) n.cast_nonneg).trans (h n)

theorem exp_log (ha : 0 < a) : a.log.exp = a :=
  (a.is_log.exp fun n => (mul_le_mul_of_nonneg_left (le_abs_self _) n.cast_nonneg).trans (a.mul_log_le_logU n)).unique
    a.is_out ((out_pos ha).mono fun _ => Real.exp_log)

theorem exp_pos (h : ∀ n : ℕ, n * |a| ≤ I.logU) : 0 < a.exp := by
  have t := a.is_out.neg.exp fun n => (mul_le_mul_of_nonneg_left (neg_le_abs a) n.cast_nonneg).trans (h n)
  exact (I.is_zero.le (is_exp h) (.of_forall fun _ => Real.exp_nonneg _)).lt_of_ne'
    (left_ne_zero_of_mul_eq_one (((is_exp h).mul t).unique I.is_one (by simp [← Real.exp_add])))

theorem log_exp (h : ∀ n : ℕ, n * |a| ≤ I.logU) : a.exp.log = a :=
  ((is_exp h).log (exp_pos h)).unique a.is_out (by simp)

theorem exists_log_eq (h : |a| ≤ b.log) : ∃ c : I.K, 0 < c ∧ c.log = a :=
  have k (n : ℕ) := (mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) n.cast_nonneg).trans (b.mul_log_le_logU n)
  ⟨_, exp_pos k, log_exp k⟩

def sqrt (a : I.K) : I.K := I.st fun i => √(a.out i)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.IsTameRepresentative.sqrt (s : I.IsTameRepresentative f a) : I.IsTameRepresentative (fun i => √(f i)) a.sqrt := by
  have k {f} (s : I.IsTameRepresentative f a) : 0 ≤ I.st (fun i => √(f i)) ∧ I.st (fun i => √(f i)) ^ 2 = Max.max a 0 :=
    ⟨I.is_zero.le s.tame.sqrt.is (by simp), (s.tame.sqrt.is.pow 2).unique (s.max I.is_zero) (.of_forall fun _ => Real.sq_sqrt')⟩
  exact ⟨s.tame.sqrt, (sq_eq_sq₀ (k s).1 (k a.is_out).1).1 ((k s).2.trans (k a.is_out).2.symm)⟩

theorem sqrt_nonneg (a : I.K) : 0 ≤ a.sqrt := I.is_zero.le a.is_out.sqrt (by simp)

theorem sq_sqrt (h : 0 ≤ a) : a.sqrt ^ 2 = a :=
  (a.is_out.sqrt.pow 2).unique a.is_out ((out_nonneg h).mono fun _ => Real.sq_sqrt)

theorem sqrt_sq (h : 0 ≤ a) : (a ^ 2).sqrt = a := (sq_eq_sq₀ (sqrt_nonneg _) h).1 (sq_sqrt (sq_nonneg a))
theorem sqrt_pos (h : 0 < a) : 0 < a.sqrt := by nlinarith [sq_sqrt h.le, a.sqrt_nonneg]

@[gcongr] theorem sqrt_le_sqrt (h : a ≤ b) : a.sqrt ≤ b.sqrt :=
  a.is_out.sqrt.le b.is_out.sqrt ((le_iff_out.1 h).mono fun _ => Real.sqrt_le_sqrt)

theorem sqrt_mul (h : 0 ≤ a) (b : I.K) : (a * b).sqrt = a.sqrt * b.sqrt :=
  (a.is_out.mul b.is_out).sqrt.unique (a.is_out.sqrt.mul b.is_out.sqrt) ((out_nonneg h).mono fun _ k => Real.sqrt_mul k _)

theorem exists_root (h : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) : ∃ b ≥ 0, b ^ n = a := by
  have e := (out_nonneg h).mono fun i k => Real.rpow_inv_natCast_pow k hn
  have pos := (out_nonneg h).mono fun i k => Real.rpow_nonneg k (n : ℝ)⁻¹
  have t : I.Tame fun i => a.out i ^ (n : ℝ)⁻¹ := ((I.tame_const 1).max a.is_out.tame).of_le <| by
    filter_upwards [e, pos] with i e pos
    rw [abs_of_nonneg pos, le_max_iff]
    exact (le_total _ 1).imp_right fun k => (le_self_pow₀ k hn).trans e.le
  exact ⟨_, I.is_zero.le t.is pos, (t.is.pow n).unique a.is_out e⟩

def Large (a : I.K) : Prop := ∀ n : ℕ, n ≤ a

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.IsTameRepresentative.large_iff (s : I.IsTameRepresentative f a) : a.Large ↔ Tendsto f I.𝒰 atTop := by
  refine ⟨fun h => tendsto_atTop.2 fun r => ?_, fun h n => (I.is_natCast n).le s (h.eventually_ge_atTop _)⟩
  exact ((I.is_natCast ⌈r⌉₊).eventually_lt s (lt_of_lt_of_le (by simp) (h (⌈r⌉₊ + 1)))).mono fun _ k =>
    (Nat.le_ceil r).trans k.le

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.large_logU (I : Index) : I.logU.Large :=
  I.isTameRepresentative_logU.large_iff.2 (Real.tendsto_log_atTop.comp I.tendsto)

namespace Large

theorem ofNat_le (h : a.Large) (n : ℕ) [n.AtLeastTwo] : ofNat(n) ≤ a := h n

theorem tendsto (h : a.Large) : Tendsto a.out I.𝒰 atTop := a.is_out.large_iff.1 h

theorem one_le (h : a.Large) : 1 ≤ a := by simpa using h 1
theorem pos (h : a.Large) : 0 < a := one_pos.trans_le h.one_le
theorem real_le (h : a.Large) (r : ℝ) : I.real r ≤ a := (I.is_const r).le a.is_out (h.tendsto.eventually_ge_atTop r)
theorem mono (h : a.Large) (le : a ≤ b) : b.Large := fun n => (h n).trans le
theorem pow (h : a.Large) {n : ℕ} (hn : n ≠ 0) : (a ^ n).Large := h.mono (le_self_pow₀ h.one_le hn)

theorem of_pow {n : ℕ} (h : (a ^ n).Large) (ha : 0 ≤ a) : a.Large := fun m =>
  (lt_of_pow_lt_pow_left₀ n ha (lt_of_lt_of_le (by simp) (h (m ^ n + 1)))).le

theorem div (h : a.Large) {n : ℕ} (hn : n ≠ 0) : (a / n).Large := fun m =>
  (le_div_iff₀ (by positivity)).2 (by simpa using h (m * n))

theorem log (h : a.Large) : a.log.Large := a.is_log.large_iff.2 (Real.tendsto_log_atTop.comp h.tendsto)

theorem mul_pow_le (h : a.Large) (C : ℕ) {m n : ℕ} (lt : m < n) : C * a ^ m ≤ a ^ n :=
  (mul_le_mul_of_nonneg_right (h C) (pow_pos h.pos m).le).trans (pow_succ' a m ▸ pow_le_pow_right₀ h.one_le lt)

theorem mul_log_pow_le (h : a.Large) (C n : ℕ) : C * a.log ^ n ≤ a := by
  refine ((I.is_natCast C).mul (a.is_log.pow n)).le a.is_out ?_
  filter_upwards [h.tendsto.eventually ((Real.isLittleO_pow_log_id_atTop (n := n)).const_mul_left (C : ℝ)).eventuallyLE,
    out_pos h.pos] with i k p using (le_abs_self _).trans (k.trans (abs_of_pos p).le)

end Large
end K
end FiniteCoverTheory.DivisibilityMarkings.Index

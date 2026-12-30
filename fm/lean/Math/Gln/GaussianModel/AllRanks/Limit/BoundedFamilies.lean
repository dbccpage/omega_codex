import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp

namespace Grand.Limit

variable {ι κ E F : Type*} {R R' : ι → ℝ}

def big (r : ℝ) : ℝ := max 2 |r|

theorem two_le_big (r : ℝ) : 2 ≤ big r := le_max_left _ _
theorem one_le_big (r : ℝ) : 1 ≤ big r := one_le_two.trans (two_le_big r)
theorem big_pos (r : ℝ) : 0 < big r := one_pos.trans_le (one_le_big r)
theorem abs_le_big (r : ℝ) : |r| ≤ big r := le_max_right _ _
theorem le_big (r : ℝ) : r ≤ big r := (le_abs_self r).trans (abs_le_big r)
theorem big_eq {r : ℝ} (h : 2 ≤ r) : big r = r := by rw [big, abs_of_nonneg (by linarith), max_eq_right h]
theorem big_le {r : ℝ} (h : 1 ≤ r) : big r ≤ 2 * r := by
  rw [big, abs_of_nonneg (by linarith)]; exact max_le (by linarith) (by linarith)
@[simp] theorem big_big (r : ℝ) : big (big r) = big r := big_eq (two_le_big r)
theorem big_pow_le (r : ℝ) {a b : ℕ} (h : a ≤ b) : big r ^ a ≤ big r ^ b := pow_le_pow_right₀ (one_le_big r) h

theorem exists_le_big_pow (M : ℝ) : ∃ C : ℕ, ∀ r, M ≤ big r ^ C := by
  obtain ⟨C, h⟩ := pow_unbounded_of_one_lt M one_lt_two
  exact ⟨C, fun r => h.le.trans (pow_le_pow_left₀ zero_le_two (two_le_big r) C)⟩

abbrev Scale (ι : Type*) := ι → ℝ

@[fun_prop] def Bounded [Norm E] (R : Scale ι) (f : ι → E) : Prop := ∃ C : ℕ, ∀ i, ‖f i‖ ≤ big (R i) ^ C

@[fun_prop] def Negligible [Norm E] (R : Scale ι) (f : ι → E) : Prop := ∀ K : ℕ, ∃ M : ℝ, ∀ i, big (R i) ^ K * ‖f i‖ ≤ M

section Norm
variable [Norm E] [Norm F] {f f' : ι → E} {g : ι → F} {b : ι → ℝ}

theorem Bounded.mono (hg : Bounded R g) (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : Bounded R f :=
  let ⟨C, hC⟩ := hg; ⟨C, fun i => (h i).trans (hC i)⟩

theorem Bounded.of_le (hb : Bounded R b) (h : ∀ i, ‖f i‖ ≤ b i) : Bounded R f := hb.mono fun i => (h i).trans (le_abs_self _)

theorem Bounded.congr (hf : Bounded R f) (h : ∀ i, f i = f' i) : Bounded R f' := funext h ▸ hf

theorem Bounded.comp (hf : Bounded R f) (e : κ → ι) : Bounded (fun k => R (e k)) fun k => f (e k) :=
  let ⟨C, hC⟩ := hf; ⟨C, fun _ => hC _⟩

theorem Negligible.mono (hg : Negligible R g) (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : Negligible R f := fun K =>
  let ⟨M, hM⟩ := hg K; ⟨M, fun i => (mul_le_mul_of_nonneg_left (h i) (pow_pos (big_pos _) K).le).trans (hM i)⟩

theorem Negligible.of_le (hb : Negligible R b) (h : ∀ i, ‖f i‖ ≤ b i) : Negligible R f := hb.mono fun i => (h i).trans (le_abs_self _)

theorem Negligible.congr (hf : Negligible R f) (h : ∀ i, f i = f' i) : Negligible R f' := funext h ▸ hf

theorem Negligible.comp (hf : Negligible R f) (e : κ → ι) : Negligible (fun k => R (e k)) fun k => f (e k) := fun K =>
  let ⟨M, hM⟩ := hf K; ⟨M, fun _ => hM _⟩

theorem Bounded.of_le_mul_big (M : ℝ) (C : ℕ) (h : ∀ i, ‖f i‖ ≤ M * big (R i) ^ C) : Bounded R f := by
  obtain ⟨a, ha⟩ := exists_le_big_pow M
  exact ⟨a + C, fun i => (h i).trans (by rw [pow_add]; exact mul_le_mul_of_nonneg_right (ha _) (pow_pos (big_pos _) C).le)⟩

theorem Bounded.of_le_mul_pow (M : ℝ) (C : ℕ) (h : ∀ i, ‖f i‖ ≤ M * R i ^ C) : Bounded R f :=
  .of_le_mul_big |M| C fun i => (h i).trans <| (le_abs_self _).trans <| by rw [abs_mul, abs_pow]; gcongr; exact abs_le_big _

theorem Bounded.of_le_const (M : ℝ) (h : ∀ i, ‖f i‖ ≤ M) : Bounded R f := .of_le_mul_pow M 0 (by simpa using h)

@[fun_prop] theorem Bounded.const (c : E) : Bounded R fun _ => c := .of_le_const ‖c‖ fun _ => le_rfl

@[fun_prop] theorem Bounded.self : Bounded R fun i => R i := ⟨1, fun i => by simpa using abs_le_big (R i)⟩

theorem bounded_iff_two_le (hR : ∀ i, 2 ≤ R i) : Bounded R f ↔ ∃ C : ℕ, ∀ i, ‖f i‖ ≤ R i ^ C := by
  simp only [Bounded, big_eq (hR _)]

theorem bounded_iff (hR : ∀ i, 1 ≤ R i) : Bounded R f ↔ ∃ (M : ℝ) (C : ℕ), 0 < M ∧ ∀ i, ‖f i‖ ≤ M * R i ^ C :=
  ⟨fun ⟨C, h⟩ => ⟨2 ^ C, C, by positivity, fun i => (h i).trans <| by rw [← mul_pow]; exact pow_le_pow_left₀ (big_pos _).le (big_le (hR i)) C⟩,
    fun ⟨M, C, _, h⟩ => .of_le_mul_pow M C h⟩

theorem Bounded.exists_le (hb : Bounded R b) : ∃ C : ℕ, ∀ i, b i ≤ big (R i) ^ C :=
  let ⟨C, hC⟩ := hb; ⟨C, fun i => (le_abs_self _).trans (hC i)⟩

theorem Bounded.exists_big_le (hb : Bounded R b) : ∃ C : ℕ, ∀ i, big (b i) ≤ big (R i) ^ C := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C + 1, fun i => max_le ((two_le_big (R i)).trans (le_self_pow₀ (one_le_big _) C.succ_ne_zero)) ((hC i).trans (big_pow_le _ C.le_succ))⟩

theorem Bounded.trans (hf : Bounded R' f) (h : Bounded R R') : Bounded R f := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨c, hc⟩ := h.exists_big_le
  exact ⟨c * a, fun i => (ha i).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (big_pos _).le (hc i) a)⟩

theorem Bounded.of_exists [Finite κ] {g : κ → ι → F} (hg : ∀ k, Bounded R (g k)) (h : ∀ i, ∃ k, ‖f i‖ ≤ ‖g k i‖) : Bounded R f := by
  choose C hC using hg
  obtain ⟨c, hc⟩ := Finite.exists_le C
  exact ⟨c, fun i => let ⟨k, hk⟩ := h i; hk.trans ((hC k i).trans (big_pow_le _ (hc k)))⟩

theorem Negligible.of_exists [Finite κ] {g : κ → ι → F} (hg : ∀ k, Negligible R (g k)) (h : ∀ i, ∃ k, ‖f i‖ ≤ ‖g k i‖) : Negligible R f := by
  intro K
  choose M hM using fun k => hg k K
  obtain ⟨c, hc⟩ := Finite.exists_le M
  exact ⟨c, fun i => let ⟨k, hk⟩ := h i; (mul_le_mul_of_nonneg_left hk (pow_pos (big_pos _) K).le).trans ((hM k i).trans (hc k))⟩

theorem Bounded.by_cases (p : ι → Prop) (h : Bounded (fun i : {i // p i} => R i) fun i => f i)
    (h' : Bounded (fun i : {i // ¬p i} => R i) fun i => f i) : Bounded R f := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, hc⟩ := h'
  exact ⟨max a c, fun i => (em (p i)).elim (fun hi => (ha ⟨i, hi⟩).trans (big_pow_le _ (le_max_left a c)))
    fun hi => (hc ⟨i, hi⟩).trans (big_pow_le _ (le_max_right a c))⟩

theorem Negligible.by_cases (p : ι → Prop) (h : Negligible (fun i : {i // p i} => R i) fun i => f i)
    (h' : Negligible (fun i : {i // ¬p i} => R i) fun i => f i) : Negligible R f := fun K => by
  obtain ⟨a, ha⟩ := h K
  obtain ⟨c, hc⟩ := h' K
  exact ⟨max a c, fun i => (em (p i)).elim (fun hi => (ha ⟨i, hi⟩).trans (le_max_left a c)) fun hi => (hc ⟨i, hi⟩).trans (le_max_right a c)⟩

@[fun_prop] theorem Bounded.ite {p : ι → Prop} [DecidablePred p] (hf : Bounded R f) (hf' : Bounded R f') :
    Bounded R fun i => if p i then f i else f' i :=
  .by_cases p ((hf.comp Subtype.val).congr fun i => by simp [i.2]) ((hf'.comp Subtype.val).congr fun i => by simp [i.2])

@[fun_prop] theorem Negligible.ite {p : ι → Prop} [DecidablePred p] (hf : Negligible R f) (hf' : Negligible R f') :
    Negligible R fun i => if p i then f i else f' i :=
  .by_cases p ((hf.comp Subtype.val).congr fun i => by simp [i.2]) ((hf'.comp Subtype.val).congr fun i => by simp [i.2])

theorem Negligible.exists_le (hf : Negligible R f) : ∃ M, ∀ i, ‖f i‖ ≤ M := by simpa using hf 0

@[fun_prop] theorem Negligible.bounded (hf : Negligible R f) : Bounded R f := let ⟨M, h⟩ := hf.exists_le; .of_le_const M h

end Norm

section Group
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {f f' : ι → E} {g : ι → F} {a b : ι → ℝ}

theorem Negligible.trans (hf : Negligible R' f) (h : Bounded R' R) : Negligible R f := fun K => by
  obtain ⟨c, hc⟩ := h.exists_big_le
  obtain ⟨M, hM⟩ := hf (c * K)
  refine ⟨M, fun i => le_trans ?_ (hM i)⟩
  rw [pow_mul]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (big_pos _).le (hc i) K) (norm_nonneg _)

theorem negligible_iff (hR : ∀ i, 1 ≤ R i) : Negligible R f ↔ ∀ K : ℕ, ∃ M : ℝ, ∀ i, ‖f i‖ ≤ M / R i ^ K := by
  refine forall_congr' fun K => ?_
  have h0 (i) : 0 < R i := one_pos.trans_le (hR i)
  simp only [le_div_iff₀' (pow_pos (h0 _) K)]
  refine ⟨fun ⟨M, h⟩ => ⟨M, fun i => le_trans ?_ (h i)⟩, fun ⟨M, h⟩ => ⟨2 ^ K * M, fun i => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i).le (le_big _) K) (norm_nonneg _)
  · calc _ ≤ (2 * R i) ^ K * ‖f i‖ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (big_pos _).le (big_le (hR i)) K) (norm_nonneg _)
      _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr; exact h i

@[fun_prop] theorem Bounded.norm (hf : Bounded R f) : Bounded R fun i => ‖f i‖ := hf.mono fun _ => (norm_norm _).le
@[fun_prop] theorem Negligible.norm (hf : Negligible R f) : Negligible R fun i => ‖f i‖ := hf.mono fun _ => (norm_norm _).le
theorem Bounded.of_norm (hf : Bounded R fun i => ‖f i‖) : Bounded R f := hf.of_le fun _ => le_rfl
theorem Negligible.of_norm (hf : Negligible R fun i => ‖f i‖) : Negligible R f := hf.of_le fun _ => le_rfl
@[fun_prop] theorem Bounded.neg (hf : Bounded R f) : Bounded R fun i => -f i := hf.mono fun _ => (norm_neg _).le
@[fun_prop] theorem Negligible.neg (hf : Negligible R f) : Negligible R fun i => -f i := hf.mono fun _ => (norm_neg _).le
@[fun_prop] theorem Negligible.zero : Negligible R fun _ => (0 : E) := fun _ => ⟨0, by simp⟩

@[fun_prop] theorem Bounded.add (hf : Bounded R f) (hf' : Bounded R f') : Bounded R fun i => f i + f' i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨c, hc⟩ := hf'
  refine .of_le_mul_big 2 (max a c) fun i => (norm_add_le _ _).trans ?_
  linarith [ha i, hc i, big_pow_le (R i) (le_max_left a c), big_pow_le (R i) (le_max_right a c)]

@[fun_prop] theorem Negligible.add (hf : Negligible R f) (hf' : Negligible R f') : Negligible R fun i => f i + f' i := fun K => by
  obtain ⟨a, ha⟩ := hf K
  obtain ⟨c, hc⟩ := hf' K
  exact ⟨a + c, fun i => (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_pos (big_pos _) K).le).trans (by linarith [ha i, hc i])⟩

@[fun_prop] theorem Bounded.sub (hf : Bounded R f) (hf' : Bounded R f') : Bounded R fun i => f i - f' i := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

@[fun_prop] theorem Negligible.sub (hf : Negligible R f) (hf' : Negligible R f') : Negligible R fun i => f i - f' i := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

theorem Negligible.symm (h : Negligible R fun i => f i - f' i) : Negligible R fun i => f' i - f i := by simpa using h.neg

theorem Negligible.triangle {f'' : ι → E} (h : Negligible R fun i => f i - f' i) (h' : Negligible R fun i => f' i - f'' i) :
    Negligible R fun i => f i - f'' i := by simpa using h.add h'

theorem Bounded.of_le_mul {G : Type*} [Norm G] {x : ι → G} (hf : Bounded R f) (hg : Bounded R g) (h : ∀ i, ‖x i‖ ≤ ‖f i‖ * ‖g i‖) :
    Bounded R x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨c, hc⟩ := hg
  exact ⟨a + c, fun i => (h i).trans (by rw [pow_add]; exact mul_le_mul (ha i) (hc i) (norm_nonneg _) (pow_pos (big_pos _) a).le)⟩

theorem Negligible.of_le_mul {G : Type*} [Norm G] {x : ι → G} (hf : Negligible R f) (hg : Bounded R g) (h : ∀ i, ‖x i‖ ≤ ‖f i‖ * ‖g i‖) :
    Negligible R x := fun K => by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨M, hM⟩ := hf (K + c)
  refine ⟨M, fun i => le_trans ?_ (hM i)⟩
  rw [pow_add, mul_assoc, mul_comm _ ‖f i‖]
  exact mul_le_mul_of_nonneg_left ((h i).trans (mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _))) (pow_pos (big_pos _) K).le

theorem Negligible.exists_mul_le (hf : Negligible R f) (hb : Bounded R b) : ∃ M, ∀ i, b i * ‖f i‖ ≤ M := by
  obtain ⟨M, h⟩ := (hf.of_le_mul hb (x := fun i => b i * ‖f i‖) fun i => by simp [mul_comm]).exists_le
  exact ⟨M, fun i => (le_abs_self _).trans (h i)⟩

@[fun_prop] theorem Bounded.sum {s : Finset κ} {f : κ → ι → E} (h : ∀ k ∈ s, Bounded R (f k)) : Bounded R fun i => ∑ k ∈ s, f k i := by
  induction s using Finset.cons_induction with
  | empty => simpa using Bounded.const (0 : E)
  | cons k s hk ih => simpa only [Finset.sum_cons] using (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

@[fun_prop] theorem Negligible.sum {s : Finset κ} {f : κ → ι → E} (h : ∀ k ∈ s, Negligible R (f k)) : Negligible R fun i => ∑ k ∈ s, f k i := by
  induction s using Finset.cons_induction with
  | empty => simpa using Negligible.zero (E := E)
  | cons k s hk ih => simpa only [Finset.sum_cons] using (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Group

section Ring
variable [SeminormedRing E] {f g : ι → E}

@[fun_prop] theorem Bounded.mul (hf : Bounded R f) (hg : Bounded R g) : Bounded R fun i => f i * g i := hf.of_le_mul hg fun _ => norm_mul_le _ _
@[fun_prop] theorem Negligible.mul_bounded (hf : Negligible R f) (hg : Bounded R g) : Negligible R fun i => f i * g i :=
  hf.of_le_mul hg fun _ => norm_mul_le _ _
@[fun_prop] theorem Bounded.mul_negligible (hf : Bounded R f) (hg : Negligible R g) : Negligible R fun i => f i * g i :=
  hg.of_le_mul hf fun _ => (norm_mul_le _ _).trans (mul_comm _ _).le

@[fun_prop] theorem Bounded.pow (hf : Bounded R f) (k : ℕ) : Bounded R fun i => f i ^ k := by
  induction k with
  | zero => simpa using Bounded.const (1 : E)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

@[fun_prop] theorem Bounded.prod [SeminormedCommRing F] {s : Finset κ} {f : κ → ι → F} (h : ∀ k ∈ s, Bounded R (f k)) :
    Bounded R fun i => ∏ k ∈ s, f k i := by
  induction s using Finset.cons_induction with
  | empty => simpa using Bounded.const (1 : F)
  | cons k s hk ih => simpa only [Finset.prod_cons] using (h k (by simp)).mul (ih fun j hj => h j (by simp [hj]))

@[fun_prop] theorem Bounded.div_const [NormedField F] {f : ι → F} (hf : Bounded R f) (c : F) : Bounded R fun i => f i / c := by
  simpa only [div_eq_mul_inv] using hf.mul (.const c⁻¹)

@[fun_prop] theorem Negligible.div_const [NormedField F] {f : ι → F} (hf : Negligible R f) (c : F) : Negligible R fun i => f i / c := by
  simpa only [div_eq_mul_inv] using hf.mul_bounded (.const c⁻¹)

theorem Bounded.div [NormedField F] {f g : ι → F} (hf : Bounded R f) (hg : Bounded R fun i => (g i)⁻¹) : Bounded R fun i => f i / g i := by
  simpa only [div_eq_mul_inv] using hf.mul hg

theorem Negligible.div [NormedField F] {f g : ι → F} (hf : Negligible R f) (hg : Bounded R fun i => (g i)⁻¹) : Negligible R fun i => f i / g i := by
  simpa only [div_eq_mul_inv] using hf.mul_bounded hg

end Ring

section Real
variable {a b : ι → ℝ}

theorem Bounded.of_abs_le (hb : Bounded R b) (h : ∀ i, |a i| ≤ b i) : Bounded R a := hb.of_le h
theorem Negligible.of_abs_le (hb : Negligible R b) (h : ∀ i, |a i| ≤ b i) : Negligible R a := hb.of_le h
theorem Bounded.of_nonneg (hb : Bounded R b) (h0 : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ b i) : Bounded R a :=
  hb.of_abs_le fun i => (abs_of_nonneg (h0 i)).trans_le (h i)
theorem Negligible.of_nonneg (hb : Negligible R b) (h0 : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ b i) : Negligible R a :=
  hb.of_abs_le fun i => (abs_of_nonneg (h0 i)).trans_le (h i)
@[fun_prop] theorem Bounded.abs (ha : Bounded R a) : Bounded R fun i => |a i| := ha.norm
@[fun_prop] theorem Negligible.abs (ha : Negligible R a) : Negligible R fun i => |a i| := ha.norm
@[fun_prop] theorem Bounded.ofReal (ha : Bounded R a) : Bounded R fun i => (a i : ℂ) := ha.mono fun _ => (Complex.norm_real _).le
@[fun_prop] theorem Negligible.ofReal (ha : Negligible R a) : Negligible R fun i => (a i : ℂ) := ha.mono fun _ => (Complex.norm_real _).le

private theorem abs_max_le (x y : ℝ) : |max x y| ≤ |x| + |y| := abs_max_le_max_abs_abs.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
private theorem abs_min_le (x y : ℝ) : |min x y| ≤ |x| + |y| := abs_min_le_max_abs_abs.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

@[fun_prop] theorem Bounded.max (ha : Bounded R a) (hb : Bounded R b) : Bounded R fun i => max (a i) (b i) :=
  (ha.abs.add hb.abs).of_abs_le fun _ => abs_max_le _ _
@[fun_prop] theorem Bounded.min (ha : Bounded R a) (hb : Bounded R b) : Bounded R fun i => min (a i) (b i) :=
  (ha.abs.add hb.abs).of_abs_le fun _ => abs_min_le _ _
@[fun_prop] theorem Negligible.max (ha : Negligible R a) (hb : Negligible R b) : Negligible R fun i => max (a i) (b i) :=
  (ha.abs.add hb.abs).of_abs_le fun _ => abs_max_le _ _
@[fun_prop] protected theorem Bounded.big (ha : Bounded R a) : Bounded R fun i => big (a i) := (Bounded.const 2).max ha.abs

@[fun_prop] theorem Bounded.sqrt (ha : Bounded R a) : Bounded R fun i => √(a i) :=
  ha.big.of_nonneg (fun _ => Real.sqrt_nonneg _) fun i => Real.sqrt_le_iff.2 ⟨(big_pos _).le, (le_big _).trans (le_self_pow₀ (one_le_big _) two_ne_zero)⟩

theorem Bounded.rpow (ha : Bounded R a) {s : ℝ} (hs : 0 ≤ s) : Bounded R fun i => a i ^ s :=
  (ha.big.pow ⌈s⌉₊).of_abs_le fun i => (Real.abs_rpow_le_abs_rpow _ _).trans <| (Real.rpow_le_rpow (abs_nonneg _) (abs_le_big _) hs).trans <| by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (one_le_big _) (Nat.le_ceil s)

theorem Bounded.log (ha : Bounded R a) (h : ∀ i, 1 ≤ a i) : Bounded R fun i => Real.log (a i) :=
  ha.of_nonneg (fun i => Real.log_nonneg (h i)) fun i => Real.log_le_self (zero_le_one.trans (h i))

theorem Bounded.inv_of_le {c : ℝ} (hc : 0 < c) (h : ∀ i, c ≤ a i) : Bounded R fun i => (a i)⁻¹ :=
  (Bounded.const c⁻¹).of_nonneg (fun i => inv_nonneg.2 (hc.le.trans (h i))) fun i => inv_anti₀ hc (h i)

theorem Bounded.ceil (ha : Bounded R a) : Bounded R fun i => (⌈a i⌉₊ : ℝ) :=
  (ha.abs.add (.const 1)).of_nonneg (fun _ => Nat.cast_nonneg _) fun i =>
    (Nat.cast_le.2 (Nat.ceil_mono (le_abs_self (a i)))).trans (Nat.ceil_lt_add_one (abs_nonneg _)).le

theorem Negligible.rpow (ha : Negligible R a) {s : ℝ} (hs : 0 < s) : Negligible R fun i => a i ^ s := fun K => by
  obtain ⟨M, hM⟩ := ha.exists_mul_le ((Bounded.self.big.pow K).rpow (inv_nonneg.2 hs.le))
  refine ⟨M ^ s, fun i => ?_⟩
  have h := (pow_pos (big_pos (R i)) K).le
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) (hM i) hs.le)
  rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.rpow_inv_rpow h hs.ne']
  exact mul_le_mul_of_nonneg_left (Real.abs_rpow_le_abs_rpow _ _) h

@[fun_prop] theorem Negligible.sqrt (ha : Negligible R a) : Negligible R fun i => √(a i) := by
  simpa only [Real.sqrt_eq_rpow] using ha.rpow (s := 1 / 2) (by norm_num)

theorem negligible_exp_neg {T : ι → ℝ} (hT : Bounded T R) (h0 : ∀ i, 0 ≤ T i) {c : ℝ} (hc : 0 < c) :
    Negligible R fun i => Real.exp (-(c * T i)) := by
  refine Negligible.trans (fun K => ⟨K.factorial * Real.exp (c * 2) / c ^ K, fun i => ?_⟩) hT
  have h1 : big (T i) ≤ 2 + T i := max_le (by linarith [h0 i]) (by rw [abs_of_nonneg (h0 i)]; linarith)
  have h2 := (Real.pow_div_factorial_le_exp (c * big (T i)) (mul_pos hc (big_pos _)).le K).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hc.le))
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, Real.exp_add] at h2
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

end Real

class PowSMul (K E : Type*) [Norm K] [Norm E] [SMul K E] : Prop where
  out : ∃ s : ℝ, 0 < s ∧ ∀ (c : K) (x : E), ‖c • x‖ ≤ ‖c‖ ^ s * ‖x‖

section Module
variable {K : Type*} [SeminormedAddCommGroup K] [SeminormedAddCommGroup E]

instance [SMulZeroClass K E] [IsBoundedSMul K E] : PowSMul K E := ⟨1, one_pos, fun c x => by simpa using norm_smul_le c x⟩

variable [SMul K E] [PowSMul K E] {c : ι → K} {f : ι → E}

private theorem smul_le : ∃ s : ℝ, 0 < s ∧ ∀ (c : K) (x : E), ‖c • x‖ ≤ ‖‖c‖ ^ s‖ * ‖x‖ :=
  let ⟨s, hs, h⟩ := PowSMul.out (K := K) (E := E); ⟨s, hs, fun c x => (h c x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))⟩

@[fun_prop] theorem Bounded.smul (hc : Bounded R c) (hf : Bounded R f) : Bounded R fun i => c i • f i :=
  let ⟨_, hs, h⟩ := smul_le (K := K) (E := E); (hc.norm.rpow hs.le).of_le_mul hf fun _ => h _ _
@[fun_prop] theorem Negligible.smul_bounded (hc : Negligible R c) (hf : Bounded R f) : Negligible R fun i => c i • f i :=
  let ⟨_, hs, h⟩ := smul_le (K := K) (E := E); (hc.norm.rpow hs).of_le_mul hf fun _ => h _ _
@[fun_prop] theorem Bounded.smul_negligible (hc : Bounded R c) (hf : Negligible R f) : Negligible R fun i => c i • f i :=
  let ⟨_, hs, h⟩ := smul_le (K := K) (E := E); hf.of_le_mul (hc.norm.rpow hs.le) fun _ => (h _ _).trans (mul_comm _ _).le

end Module

syntax "bounded" : tactic

macro "bounded_by " t:term : tactic => `(tactic| (with_reducible_and_instances apply $t) <;> (intros; bounded))

macro_rules | `(tactic| bounded) => `(tactic| first
  | with_reducible assumption | bounded_by Bounded.const | bounded_by Bounded.self | bounded_by Negligible.zero
  | bounded_by Bounded.add | bounded_by Bounded.sub | bounded_by Bounded.neg | bounded_by Bounded.mul | bounded_by Bounded.pow
  | bounded_by Bounded.smul | bounded_by Bounded.div | bounded_by Bounded.abs | bounded_by Bounded.norm | bounded_by Bounded.max
  | bounded_by Bounded.min | bounded_by Bounded.big | bounded_by Bounded.sqrt | bounded_by Bounded.ofReal | bounded_by Bounded.sum
  | bounded_by Bounded.prod | bounded_by Bounded.ite | bounded_by Bounded.ceil
  | bounded_by Negligible.add | bounded_by Negligible.sub | bounded_by Negligible.neg | bounded_by Bounded.mul_negligible
  | bounded_by Negligible.mul_bounded | bounded_by Bounded.smul_negligible | bounded_by Negligible.smul_bounded | bounded_by Negligible.div
  | bounded_by Negligible.abs | bounded_by Negligible.norm | bounded_by Negligible.max | bounded_by Negligible.sqrt
  | bounded_by Negligible.ofReal | bounded_by Negligible.sum | bounded_by Negligible.ite
  | with_reducible_and_instances (apply Negligible.bounded; assumption)
  | (with_reducible apply_assumption -exfalso -symm) <;> with_reducible assumption
  | fail "bounded: no rule applies")

end Grand.Limit

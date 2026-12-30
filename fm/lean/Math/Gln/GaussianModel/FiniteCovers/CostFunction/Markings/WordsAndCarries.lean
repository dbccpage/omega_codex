import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open Entropy Real

variable {E F Ω I J κ κ' W : Type} {e e' f : ℤ} {t : ℕ}

theorem two_le_two (h : e ≤ f := by omega) : (2 : ℝ) ^ e ≤ 2 ^ f := zpow_le_zpow_right₀ one_le_two h

theorem two_add (e f : ℤ) : (2 : ℝ) ^ (e + f) = 2 ^ e * 2 ^ f := zpow_add₀ two_ne_zero ..

structure Below [Norm E] (e : ℤ) (x : E) : Prop where
  le : ‖x‖ ≤ 2 ^ e

namespace Below
section
variable [SeminormedAddCommGroup E] {x y : E}

theorem mono (h : Below e x) (l : e ≤ f := by omega) : Below f x := ⟨h.1.trans (two_le_two l)⟩
theorem congr (h : Below e x) (q : y = x) (l : e ≤ f := by omega) : Below f y := q ▸ h.mono l
@[simp] theorem zero : Below e (0 : E) := ⟨by rw [norm_zero]; positivity⟩
theorem neg (h : Below e x) : Below e (-x) := ⟨(norm_neg x).trans_le h.1⟩

theorem add (h : Below e x) (k : Below f y) : Below (max e f + 1) (x + y) :=
  ⟨by grw [norm_add_le, (h.mono (le_max_left e f)).1, (k.mono (le_max_right e f)).1, two_add, zpow_one, mul_two]⟩

theorem sub (h : Below e x) (k : Below f y) : Below (max e f + 1) (x - y) := sub_eq_add_neg x y ▸ h.add k.neg

theorem smul [NormedSpace ℝ E] {r : ℝ} (h : Below e r) (k : Below f x) : Below (e + f) (r • x) := ⟨by grw [norm_smul, h.1, k.1, two_add]⟩

theorem list_sum {s : List E} (n : (s.length : ℝ) ≤ 2 ^ e) (h : ∀ x ∈ s, Below f x) : Below (e + f) s.sum := by
  suffices ‖s.sum‖ ≤ s.length * 2 ^ f from ⟨by grw [this, n, two_add]⟩
  clear n
  induction s with
  | nil => simp
  | cons x s i => rw [List.forall_mem_cons] at h; grw [List.sum_cons, norm_add_le, h.1.1, i h.2]; simp [add_mul, add_comm]

end

theorem mul [SeminormedRing E] {x y : E} (h : Below e x) (k : Below f y) : Below (e + f) (x * y) := ⟨by grw [norm_mul_le, h.1, k.1, two_add]⟩
theorem zpow (e : ℤ) : Below e ((2 : ℝ) ^ e) := ⟨by simp⟩
theorem pow (n : ℕ) : Below n ((2 : ℝ) ^ n) := ⟨by simp⟩
theorem of_le {x : ℝ} (p : 0 ≤ x) (h : x ≤ 2 ^ e) : Below e x := ⟨(abs_of_nonneg p).trans_le h⟩
theorem abs {x : ℝ} (h : Below e x) : |x| ≤ 2 ^ e := h.1
theorem le' {x : ℝ} (h : Below e x) : x ≤ 2 ^ e := (le_abs_self x).trans h.1
theorem floor (x : ℝ) : Below 0 (x - ⌊x⌋) := of_le (Int.fract_nonneg x) (by simpa using (Int.fract_lt_one x).le)

end Below

def Close (e : ℤ) (x : ℝ) : Prop := ∃ j : ℤ, Below e (x - j)

theorem Below.close {x : ℝ} (h : Below e x) : Close e x := ⟨0, by simpa⟩

namespace Close
variable {x y : ℝ}

theorem int (j : ℤ) : Close e j := ⟨j, by simp⟩
theorem congr (h : Close e x) (q : y = x) (l : e ≤ f := by omega) : Close f y := h.imp fun _ h => q ▸ h.mono l
theorem add : Close e x → Close f y → Close (max e f + 1) (x + y) := fun ⟨i, h⟩ ⟨j, k⟩ => ⟨i + j, (h.add k).congr (by push_cast; ring)⟩
theorem sub : Close e x → Close f y → Close (max e f + 1) (x - y) := fun ⟨i, h⟩ ⟨j, k⟩ => ⟨i - j, (h.sub k).congr (by push_cast; ring)⟩
theorem mul {d : ℤ} (b : Below e (d : ℝ)) : Close f x → Close (e + f) (d * x) := fun ⟨j, h⟩ => ⟨d * j, (b.mul h).congr (by push_cast; ring)⟩
theorem pow (t : ℕ) (h : Close f x) : Close (t + f) (2 ^ t * x) := by simpa using h.mul (d := 2 ^ t) (by simpa using Below.pow t)

theorem sum [Fintype I] {x : I → ℝ} (c : (Fintype.card I : ℝ) ≤ 2 ^ e) (h : ∀ i, Close f (x i)) : Close (e + f) (∑ i, x i) := by
  choose j h using h
  refine ⟨∑ i, j i, ⟨?_⟩⟩
  grw [Int.cast_sum, ← Finset.sum_sub_distrib, norm_sum_le_of_le _ fun i _ => (h i).1, two_add, ← c]; simp

theorem below (h : Close e x) (s : Below (-1) x) : Below e x := by
  obtain ⟨j, h⟩ := h
  rcases eq_or_ne j 0 with rfl | n; · simpa using h
  have a : (1 : ℝ) ≤ |(j : ℝ)| := mod_cast Int.one_le_abs n
  have b := s.abs; norm_num at b
  exact ⟨show |x| ≤ _ by linarith [h.abs, abs_sub_abs_le_abs_sub (j : ℝ) x, abs_sub_comm x j]⟩

end Close

def word (t : ℕ) (x : ℝ) : ZMod (2 ^ t) := ⌊2 ^ t * x⌋

theorem word_add (x : ℝ) (j : ℤ) : word t (x + j / 2 ^ t) = word t x + j := by
  rw [word, mul_add, mul_div_cancel₀ _ (by positivity), Int.floor_add_intCast, Int.cast_add, word]

theorem word_div (j : ℤ) : word t (j / 2 ^ t) = j := by simpa [word] using word_add (t := t) 0 j

theorem word_add_int (x : ℝ) (j : ℤ) : word t (x + j) = word t x := by
  have : (2 ^ t : ZMod (2 ^ t)) = 0 := mod_cast ZMod.natCast_self (2 ^ t)
  simpa [this] using word_add (t := t) x (j * 2 ^ t)

theorem close_of_word {x y : ℝ} (h : word t x = word t y) : Close (1 - t) (x - y) := by
  obtain ⟨j, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 h.symm
  have e : (⌊2 ^ t * x⌋ - ⌊2 ^ t * y⌋ : ℝ) = 2 ^ t * j := mod_cast e
  refine ⟨j, ((Below.zpow (-t)).mul ((Below.floor (2 ^ t * x)).sub (.floor (2 ^ t * y)))).congr ?_⟩
  rw [zpow_neg, zpow_natCast, eq_inv_mul_iff_mul_eq₀ (by positivity)]; linarith

variable [Fintype Ω] {k : Ω → κ} {b : ℝ}

theorem given_pi [Fintype I] {w : Ω → I → W} (h : ∀ i, given (w · i) k ≤ b) : given w k ≤ Fintype.card I * b :=
  (given_pi_le ..).trans (by simpa using Finset.sum_le_sum (s := .univ) fun i _ => h i)

theorem ent_pi' [Fintype I] {w : Ω → I → W} (h : ∀ i, ent (w · i) ≤ b) : ent w ≤ Fintype.card I * b :=
  (ent_pi_le ..).trans (by simpa using Finset.sum_le_sum (s := .univ) fun i _ => h i)

theorem ent_word_le (w : Ω → ZMod (2 ^ t)) : ent w ≤ t := (ent_le_card w).trans (by simp [logb_pow])

theorem given_word_le (X : Ω → ℝ) (c : Ω → κ') (s : ent c ≤ b) (e : ℕ) (h : ∀ x y, k x = k y → c x = c y → Close (e - t) (X x - X y)) :
    given (fun x => word t (X x)) k ≤ b + (e + 3) := by
  rcases le_total t (e + 3) with l | l
  · grw [given_le_ent, ent_word_le, l]; simpa using (ent_nonneg c).trans s
  refine (given_le_of_carry (fun x => (c x, (⌊2 ^ t * X x⌋ : ZMod (2 ^ (e + 3))))) fun x y p q => ?_).trans
    ((ent_pair_le ..).trans (add_le_add s ((ent_word_le _).trans (by simp))))
  obtain ⟨j, h⟩ := h x y p (congrArg Prod.fst q)
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrArg Prod.snd q).symm
  have small : Below (e + 2 : ℕ) (⌊2 ^ t * X x⌋ - ⌊2 ^ t * X y⌋ - 2 ^ t * j : ℝ) :=
    (((Below.pow t).mul h).sub ((Below.floor (2 ^ t * X x)).sub (.floor (2 ^ t * X y)))).congr (by ring)
  have small : |⌊2 ^ t * X x⌋ - ⌊2 ^ t * X y⌋ - 2 ^ t * j| ≤ 2 ^ (e + 2) := by have := small.abs; rw [zpow_natCast] at this; exact_mod_cast this
  refine ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 ⟨j, ?_⟩).symm
  push_cast at d ⊢
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (d.sub ((pow_dvd_pow 2 l).mul_right j)) (small.trans_lt (pow_lt_pow_right₀ one_lt_two (by omega))))

theorem given_word_le' (X : Ω → ℝ) (e : ℕ) (h : ∀ x y, k x = k y → Close (e - t) (X x - X y)) : given (fun x => word t (X x)) k ≤ e + 3 := by
  simpa using given_word_le (b := 0) X (fun _ => ()) (by simp) e fun x y p _ => h x y p

theorem gap_word_le [Fintype I] {X X' : Ω → I → ℝ} (h : ∀ x i, Below (-t) (X x i - X' x i)) :
    gap (fun x i => word t (X x i)) (fun x i => word t (X' x i)) ≤ Fintype.card I * 12 := by
  have one {X X' : Ω → I → ℝ} (h : ∀ x i, Below (-t) (X x i - X' x i)) := given_pi (k := fun x i => word t (X' x i)) fun i =>
    given_word_le' (t := t) (X · i) 3 fun x y e => ((close_of_word (congrFun e i)).add ((h x i).sub (h y i)).close).congr (by ring)
  have u := one h; have v := one (X := X') (X' := X) fun x i => by simpa using (h x i).neg
  push_cast at u v; unfold gap; linarith

abbrev Rare (e : ℤ) (Q : Ω → Prop) : Prop := Below e (pr Q)

variable {Q Q' : Ω → Prop}

theorem rare (h : pr Q ≤ 2 ^ e) : Rare e Q := .of_le (prob_nonneg₆ _) h
theorem Below.imp (h : Rare e Q) (i : ∀ x, Q' x → Q x) (l : e ≤ f := by omega) : Rare f Q' := rare ((prob_mono₇ i).trans (h.mono l).le')
theorem Below.or (h : Rare e Q) (k : Rare f Q') : Rare (max e f + 1) fun x => Q x ∨ Q' x := rare ((prob_or_le₃ ..).trans (h.add k).le')

theorem rare_exists [Fintype I] {Q : I → Ω → Prop} (c : (Fintype.card I : ℝ) ≤ 2 ^ e) (h : ∀ i, Rare f (Q i)) : Rare (e + f) fun x => ∃ i, Q i x :=
  rare (by grw [prob_exists_le₃, Finset.sum_le_sum fun i _ => (h i).le', two_add, ← c]; simp)

theorem rare_lens [Nonempty Ω] [Fintype W] [Nonempty W] (l : Lens Ω W) (h : ∀ x, Rare e fun a => Q (l.set a x)) : Rare e Q :=
  rare ((l.prob_eq_expect_lens_set Q).trans_le (Finset.expect_le Finset.univ_nonempty fun x _ => (h x).le'))

theorem rare_prod [Nonempty Ω] [Fintype W] [Nonempty W] {R : W × Ω → Prop} (h : Rare e Q) (k : ∀ x, ¬Q x → Rare f fun w => R (w, x)) :
    Rare (max e f + 1) R := by
  have a : Rare e fun x : W × Ω => Q x.2 := by rwa [Rare, uniform_snd.prob_comp_eq]
  have b : Rare f fun x : W × Ω => ¬Q x.2 ∧ R x := rare_lens .fst fun x => by
    by_cases q : Q x.2
    · simp [Rare, q]
    · simpa [q] using k _ q
  exact (a.or b).imp (by tauto)

end FiniteCoverTheory.Cost.Marks

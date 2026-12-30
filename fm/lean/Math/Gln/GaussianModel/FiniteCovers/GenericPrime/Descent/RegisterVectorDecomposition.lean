import Gln.GaussianModel.FiniteCovers.IsolatedValues.CrossingWords

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open Isolation Entropy Function Finset
variable {D n n' : ℕ} {ε κ : ℝ}

def Edge (ε : ℝ) (x : Box D n) : Prop := ∃ (i : Fin D) (m : ℤ), |((4 ^ n : ℕ) : ℝ)⁻¹ * (x i).val - m| ≤ ε

theorem four_pow (n : ℕ) : ((4 ^ n : ℕ) : ℝ) = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num

theorem prob_edge_le (l : (2 ^ n)⁻¹ ≤ ε) : pr (Edge ε : Box D n → _) ≤ D * (9 * ε) := by
  refine (prob_exists_le₃ _).trans ((sum_le_card_nsmul _ _ (9 * ε) fun i _ => ?_).trans (by simp))
  have h := Basics.pr_near_int_le (N := 4 ^ n) (θ := ((4 ^ n : ℕ) : ℝ)⁻¹) (by simp) (le_trans (by positivity) l) 0
  have : |((4 ^ n : ℕ) : ℝ)⁻¹| ≤ (2 ^ n)⁻¹ := by rw [abs_of_pos (by positivity)]; push_cast; gcongr; norm_num
  simp only [zero_add] at h
  exact ((Lens.apply (A := fun _ => ZMod (4 ^ n)) i).uniform.prob_comp_eq _).trans_le (h.trans (by linarith))

theorem vec_move {x : Box D n} (h : ¬Edge ε x) {y : Fin D → ℝ} {i} (l : 2 * |y i| ≤ ε * 2 ^ n) :
    |(x.move y).vec i - (x.vec i + y i)| ≤ (2 ^ n)⁻¹ := by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have r : |(round (2 ^ n * y i) : ℝ)| ≤ 2 * |2 ^ n * y i| := by
    have := round_le (2 ^ n * y i) 0
    simp only [Int.cast_zero, sub_zero] at this; grind
  rw [abs_mul, abs_of_pos p] at r
  rw [Box.vec, Box.move, Basics.val_add_eq (ε := ε) (by rw [four_pow, div_le_iff₀ (by positivity)]; nlinarith) fun e => h ⟨i, e⟩,
    show _ - _ = -(2 ^ n * y i - round (2 ^ n * y i)) / 2 ^ n by rw [Box.vec]; field_simp; ring, abs_div, abs_neg, abs_of_pos p, ← one_div]
  gcongr; linarith [abs_sub_round (2 ^ n * y i)]

theorem vec_nonneg (x : Box D n) (i) : 0 ≤ x.vec i := by unfold Box.vec; positivity

theorem vec_le (x : Box D n) (i) : x.vec i ≤ 2 ^ n := by
  rw [Box.vec, div_le_iff₀ (by positivity), ← four_pow]; exact_mod_cast ZMod.val_le _

abbrev High (D n : ℕ) := Fin (n + 1) → Box D n
abbrev OverlappingRegisters (D n' n : ℕ) := Box D n' × High D n

variable (κ)

def rest (h : High D n) (i : Fin D) : ℝ := ∑ r : Fin n, κ ^ (r.1 + 1) * (h r.succ).vec i

def sumUp (h : High D n) (i : Fin D) : ℝ := ∑ r : Fin (n + 1), κ ^ r.1 * (h r).vec i

def upper (h : High D n) : Box D n := (h 0).move (rest κ h)

def whole (x : OverlappingRegisters D n' n) : Box D n := (upper κ x.2).move x.1.vec

def shifted {Ω A : Type} [AddCommGroup A] (l : Lens Ω A) (d : Ω → A) (h : ∀ a x, d (l.set a x) = d x) : Lens Ω A :=
  ⟨fun x => l.get x + d x, fun a x => l.set (a - d x) x, by simp [h], by simp, by simp [h]⟩

def upperLens : Lens (OverlappingRegisters D n' n) (Box D n) :=
  shifted (Lens.snd.trans (.apply 0)) (fun x i => round (2 ^ n * rest κ x.2 i)) (by simp [rest])

def wholeLens : Lens (OverlappingRegisters D n' n) (Box D n) := shifted (upperLens κ) (fun x i => round (2 ^ n * x.1.vec i)) fun _ _ => rfl

@[simp] theorem wholeLens_get (x : OverlappingRegisters D n' n) : (wholeLens κ).get x = whole κ x := rfl

def Rare (x : OverlappingRegisters D n' n) : Prop := Edge (2 * n * κ) x.1 ∨ Edge (2 * n * κ) (upper κ x.2) ∨ ∃ r, Edge (2 * n * κ) (x.2 r)

structure Ratio (n' n : ℕ) : Prop where
  pos : 0 < n
  two_le : 2 * n' ≤ n
  ge : (2 ^ n')⁻¹ ≤ κ
  le : κ ≤ 1 / 4

variable {κ}

theorem Ratio.κ_pos (h : Ratio κ n' n) : 0 < κ := lt_of_lt_of_le (by positivity) h.ge

theorem Ratio.inv_le (h : Ratio κ n' n) : ((2 : ℝ) ^ n)⁻¹ ≤ (2 ^ n')⁻¹ := by gcongr; exacts [one_le_two, by linarith [h.two_le]]

theorem Ratio.prob_rare_le (h : Ratio κ n' n) : pr (Rare κ : OverlappingRegisters D n' n → _) ≤ (n + 3) * (D * (9 * (2 * n * κ))) := by
  have l : (2 ^ n')⁻¹ ≤ 2 * n * κ := by nlinarith [h.ge, h.κ_pos, (Nat.one_le_cast (α := ℝ)).2 h.pos]
  have k := prob_edge_le (D := D) (h.inv_le.trans l)
  refine ((prob_or_le₃ _ _).trans (add_le_add ((Lens.fst.uniform.prob_comp_eq _).trans_le (prob_edge_le l)) ((prob_or_le₃ _ _).trans
    (add_le_add (((upperLens κ).uniform.prob_comp_eq _).trans_le k) ((prob_exists_le₃ _).trans
      (sum_le_sum fun r _ => ((Lens.snd.trans (.apply (A := fun _ => Box D n) r)).uniform.prob_comp_eq _).trans_le k)))))).trans_eq ?_
  simp; ring

def shear (i : Fin D) (s : ZMod (4 ^ n) → Box D n) (d : (Fin (n + 1) → ZMod (4 ^ n)) → Box D n') (x : OverlappingRegisters D n' n) : OverlappingRegisters D n' n :=
  (x.1 + d (x.2 · i), fun r j => x.2 r j + if j = i then 0 else r.cases 0 fun r => s (x.2 r.castSucc i) j)

def slide (i : Fin D) (s : ZMod (4 ^ n) → Box D n) (d : (Fin (n + 1) → ZMod (4 ^ n)) → Box D n') (x : OverlappingRegisters D n' n) : OverlappingRegisters D n' n :=
  ((shear i s d x).1, fun r => update ((shear i s d x).2 r) i 0)

theorem Ratio.exists_slide (h : Ratio κ n' n) {i : Fin D} {v : Fin D → ℝ} (p : 0 < v i) (near : ∀ j ≠ i, |v j| ≤ κ ^ 2 * v i) {S : Set ℝ}
    (sweep : ∀ X ≥ 0, ∃ u ∈ S, |X - u * v i| ≤ κ * 2 ^ n') : ∃ s d, ∀ x : OverlappingRegisters D n' n, ∃ u ∈ S, |u * v i| ≤ (n + 2) * 2 ^ n ∧ ∀ (_ : ¬Rare κ x) j,
      |(whole κ x).vec j - ((slide i s d x).1.vec j + sumUp κ (slide i s d x).2 j + u * v j)| ≤ (n + 4) * (2 ^ n')⁻¹ := by
  choose! u mem hu using sweep
  have k0 := h.κ_pos
  have k1 : κ ≤ 1 := by linarith [h.le]
  have n1 := (Nat.one_le_cast (α := ℝ)).2 h.pos
  let X (c : Fin (n + 1) → ZMod (4 ^ n)) := ∑ r : Fin (n + 1), κ ^ r.1 * ((c r).val / 2 ^ n)
  have X0 (c) : 0 ≤ X c := by positivity
  refine ⟨fun a j => round (2 ^ n * -((a.val / 2 ^ n) / κ * (v j / v i))), fun c j => round (2 ^ n' * ((X c - u (X c) * v i) * (v j / v i))),
    fun x => ⟨_, mem _ (X0 (x.2 · i)), ?_, fun ok j => ?_⟩⟩
  · have a : X (x.2 · i) ≤ _ := sum_le_card_nsmul _ _ (2 ^ n : ℝ) fun r _ =>
      (mul_le_of_le_one_left (vec_nonneg (x.2 r) i) (pow_le_one₀ k0.le k1)).trans (vec_le ..)
    have b : κ * 2 ^ n' ≤ 1 * 2 ^ n := by gcongr; exacts [one_le_two, by linarith [h.two_le]]
    have c := abs_le.1 (hu _ (X0 (x.2 · i)))
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] at a
    rw [abs_le]; constructor <;> linarith [X0 (x.2 · i)]
  simp only [Rare, not_or, not_exists] at ok
  obtain ⟨o1, o2, o3⟩ := ok
  have fits {m : ℕ} {y : ℝ} (l : |y| ≤ κ * 2 ^ m) : 2 * |y| ≤ 2 * n * κ * 2 ^ m := by nlinarith [abs_nonneg y]
  have ratio : |v j / v i| ≤ 1 := by
    rw [abs_div, div_le_one (by positivity), abs_of_pos p]
    obtain rfl | e := eq_or_ne j i
    exacts [(abs_of_pos p).le, (near j e).trans (mul_le_of_le_one_left p.le (pow_le_one₀ k0.le k1))]
  have a : |(upper κ x.2).vec j - sumUp κ x.2 j| ≤ (2 ^ n)⁻¹ := by
    rw [show sumUp κ x.2 j = (x.2 0).vec j + rest κ x.2 j by simp [sumUp, rest, Fin.sum_univ_succ]]
    refine vec_move (o3 0) ?_
    have : |rest κ x.2 j| ≤ ∑ _r : Fin n, κ * 2 ^ n := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r _ => by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (vec_nonneg ..)]
      exact mul_le_mul (pow_le_of_le_one k0.le k1 (by simp)) (vec_le ..) (vec_nonneg ..) k0.le)
    simp at this; linarith
  have b : |(whole κ x).vec j - ((upper κ x.2).vec j + x.1.vec j)| ≤ (2 ^ n)⁻¹ := vec_move o2 <| fits <| by
    rw [abs_of_nonneg (vec_nonneg ..)]
    calc _ ≤ (2 ^ n')⁻¹ * 2 ^ (2 * n') := (vec_le ..).trans_eq (by rw [pow_mul']; field_simp)
      _ ≤ _ := by gcongr; exacts [h.ge, one_le_two, h.two_le]
  have c := vec_move (y := fun j => (X (x.2 · i) - u (X (x.2 · i)) * v i) * (v j / v i)) (i := j) o1 <| fits <| by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) ratio).trans (hu _ (X0 _))
  generalize hw : slide i _ _ x = w
  replace c : |w.1.vec j - (x.1.vec j + (X (x.2 · i) - u (X (x.2 · i)) * v i) * (v j / v i))| ≤ (2 ^ n')⁻¹ := hw ▸ c
  rw [sub_mul, mul_assoc, mul_div_cancel₀ _ p.ne'] at c
  have d : |sumUp κ w.2 j - (sumUp κ x.2 j - X (x.2 · i) * (v j / v i))| ≤ (n + 1) * (2 ^ n)⁻¹ := by
    rw [show X _ = sumUp κ x.2 i from rfl]
    obtain rfl | e := eq_or_ne j i
    · rw [show sumUp κ w.2 j = 0 by simp [← hw, slide, sumUp, Box.vec]]; simp [p.ne']; positivity
    have z : (w.2 0).vec j = (x.2 0).vec j := by simp [← hw, slide, shear, Box.vec, e]
    have s (r : Fin n) : |(w.2 r.succ).vec j - ((x.2 r.succ).vec j + -((x.2 r.castSucc).vec i / κ * (v j / v i)))| ≤ (2 ^ n)⁻¹ := by
      rw [show (w.2 r.succ).vec j = ((x.2 r.succ).move fun j => -((x.2 r.castSucc).vec i / κ * (v j / v i))).vec j by
        simp [← hw, slide, shear, Box.vec, Box.move, e]]
      refine vec_move (o3 _) (fits ?_)
      rw [abs_neg, abs_mul, abs_div, abs_div, abs_of_nonneg (vec_nonneg ..), abs_of_pos k0, abs_of_pos p]
      calc _ ≤ 2 ^ n / κ * (κ ^ 2 * v i / v i) := by gcongr; exacts [vec_le .., near j e]
        _ = _ := by field_simp
    rw [show sumUp κ w.2 j - (sumUp κ x.2 j - sumUp κ x.2 i * (v j / v i)) = ∑ r : Fin n, κ ^ (r.1 + 1) *
        ((w.2 r.succ).vec j - ((x.2 r.succ).vec j + -((x.2 r.castSucc).vec i / κ * (v j / v i)))) + κ ^ n * (x.2 (.last n)).vec i * (v j / v i) by
      have (r : ℕ) (a b : ℝ) : κ ^ (r + 1) * -(a / κ * b) = -(κ ^ r * a * b) := by field_simp; ring
      rw [sumUp, sumUp, Fin.sum_univ_succ, Fin.sum_univ_succ, sumUp, Fin.sum_univ_castSucc, z]
      simp only [mul_sub, mul_add, this, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← sum_mul, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      ring, add_one_mul]
    refine (abs_add_le ..).trans (add_le_add ((abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (2 ^ n : ℝ)⁻¹ fun r _ => ?_).trans (by simp))) ?_)
    · rw [abs_mul, abs_of_pos (by positivity)]; exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ k0.le k1)).trans (s r)
    · rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_nonneg (vec_nonneg ..)]
      have := vec_nonneg (x.2 (.last n)) i
      grw [ratio, vec_le, h.le]
      rw [← mul_pow, ← inv_pow]; norm_num
  have := h.inv_le
  rw [abs_le] at a b c d ⊢
  constructor <;> nlinarith

end FiniteCoverTheory.Generic.Descent

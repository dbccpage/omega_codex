import Mathlib
noncomputable section
namespace ArtinSoluble.L.Op.Th
open Real
variable {T V F : Type} [AddCommGroup V] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : T → V →+ F) (s : T → ℝ)

def Short (u : V) : Prop := ∃ C ≥ 0, ∀ t, ‖A t u‖ ≤ C * s t
def dq (s x : ℝ) : ℂ := (Complex.exp x - 1) / s

theorem norm_differenceQuotient_le_exp {s x M : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (h : |x| ≤ M * s) : ‖dq s x‖ ≤ exp (2 * M) := by
  have M0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) h0
  rw [dq, norm_div, Complex.norm_of_nonneg h0.le, div_le_iff₀ h0]
  calc _ ≤ |x| * exp |x| := by simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp x 1
    _ ≤ exp M * s * exp M := by gcongr <;> nlinarith [add_one_le_exp M]
    _ = _ := by rw [two_mul, exp_add]; ring

inductive Sym : (T → V → ℂ) → Prop
  | const (a : T → ℂ) (C) : (∀ t, ‖a t‖ ≤ C) → Sym fun t _ => a t
  | lin (a : V →+ ℂ) (C) : (∀ t l, s t * ‖a l‖ ≤ C * ‖A t l‖) → Sym fun t l => s t * a l
  | quot {u} : Short A s u → Sym fun t l => dq (s t) (‖A t l‖ ^ 2 - ‖A t (l + u)‖ ^ 2)
  | add {f g} : Sym f → Sym g → Sym fun t l => f t l + g t l
  | mul {f g} : Sym f → Sym g → Sym fun t l => f t l * g t l

variable {A s} {f : T → V → ℂ}
theorem Sym.c (a : ℂ) : Sym A s fun _ _ => a := .const _ _ fun _ => le_rfl

variable (h0 : ∀ t, 0 < s t) (h1 : ∀ t, s t ≤ 1)
include h0 h1

theorem Sym.pow (n : ℕ) : Sym A s fun t _ => (s t : ℂ) ^ n := .const _ 1 fun t => by
  rw [norm_pow, Complex.norm_of_nonneg (h0 t).le]; exact pow_le_one₀ (h0 t).le (h1 t)

theorem Sym.bound (h : Sym A s f) : ∃ C, ∀ t l, ‖f t l‖ ≤ exp (C * (1 + ‖A t l‖)) := by
  induction h with
  | const a C h => exact ⟨|C|, fun t l => le_trans (by nlinarith [h t, le_abs_self C, abs_nonneg C, norm_nonneg (A t l)]) (add_one_le_exp _)⟩
  | lin a C h =>
    refine ⟨|C|, fun t l => le_trans ?_ (add_one_le_exp _)⟩
    rw [norm_mul, Complex.norm_of_nonneg (h0 t).le]; nlinarith [h t l, le_abs_self C, abs_nonneg C, norm_nonneg (A t l)]
  | @quot u h =>
    obtain ⟨C, C0, h⟩ := h
    refine ⟨2 * ((2 + C) * C), fun t l => ?_⟩
    rw [mul_assoc]; refine norm_differenceQuotient_le_exp (h0 t) (h1 t) ?_
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), map_add]
    calc _ ≤ (2 + C) * (1 + ‖A t l‖) * (C * s t) := mul_le_mul
          (by nlinarith [h t, h1 t, norm_add_le (A t l) (A t u), norm_nonneg (A t l)]) ((abs_norm_sub_norm_le _ _).trans (by simpa using h t))
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  | add _ _ a b =>
    obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
    refine ⟨1 + max C D, fun t l => (norm_add_le_of_le (a t l) (b t l)).trans ?_⟩
    calc _ ≤ 2 * exp (max C D * (1 + ‖A t l‖)) := by rw [two_mul]; gcongr <;> simp
      _ ≤ _ := by rw [add_mul, exp_add]; gcongr; exact le_trans (by linarith [norm_nonneg (A t l)]) (add_one_le_exp _)
  | mul _ _ a b =>
    obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
    exact ⟨C + D, fun t l => by rw [add_mul, exp_add]; exact norm_mul_le_of_le (a t l) (b t l)⟩

theorem Sym.shift (h : Sym A s f) {v} (hv : Short A s v) : ∃ g, Sym A s g ∧ ∀ t l, f t (l + v) = f t l + s t * g t l := by
  induction h with
  | const => exact ⟨_, .c 0, by simp⟩
  | lin a => exact ⟨_, .c (a v), by simp [mul_add]⟩
  | @quot u h =>
    obtain ⟨C, C0, hC⟩ := id h; obtain ⟨D, D0, hD⟩ := hv
    refine ⟨_, ((Sym.c 1).add ((Sym.pow h0 h1 1).mul (.quot h))).mul (.const (fun t => dq (s t ^ 2) (-2 * RCLike.re (inner ℂ (A t u) (A t v)))) _
      fun t => norm_differenceQuotient_le_exp (M := 2 * C * D) (pow_pos (h0 t) 2) (pow_le_one₀ (h0 t).le (h1 t)) ?_), fun t l => ?_⟩
    · have := (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul (hC t) (hD t) (norm_nonneg _) (mul_nonneg C0 (h0 t).le)))
      rw [abs_mul, abs_neg, abs_two]; linarith
    · have := Complex.ofReal_ne_zero.2 (h0 t).ne'
      beta_reduce
      rw [show ‖A t (l + v)‖ ^ 2 - ‖A t (l + v + u)‖ ^ 2 = ‖A t l‖ ^ 2 - ‖A t (l + u)‖ ^ 2 + -2 * RCLike.re (inner ℂ (A t u) (A t v)) by
        simp only [map_add, norm_add_sq (𝕜 := ℂ), inner_add_left, inner_re_symm (A t u)]; ring]
      simp only [dq, Complex.ofReal_pow, Complex.ofReal_add, Complex.exp_add]; field_simp; ring
  | add _ _ a b =>
    obtain ⟨f, hf, a⟩ := a; obtain ⟨g, hg, b⟩ := b
    exact ⟨_, hf.add hg, fun t l => by simp only [a, b]; ring⟩
  | mul x y a b =>
    obtain ⟨f, hf, a⟩ := a; obtain ⟨g, hg, b⟩ := b
    exact ⟨_, ((hf.mul y).add (x.mul hg)).add ((Sym.pow h0 h1 1).mul (hf.mul hg)), fun t l => by simp only [a, b]; ring⟩

theorem decay {φ : V → ℂ} {w : V → ℝ} {d : ℕ} {m : T → ℝ} (sw : Summable w) (w0 : ∀ l, 0 ≤ w l)
    (hw : ∀ t l, φ l ≠ 0 → ‖φ l‖ * s t ^ d ≤ w l * ‖A t l‖ ^ d ∧ 2 * m t ≤ ‖A t l‖ ^ 2)
    (kill : (∀ t, s t = 1) ∨ ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (u : ι → V), (∀ i, Short A s (-u i)) ∧ ∀ x, ∑ i, φ (x + u i) = 0)
    {J : Type} (a : J → V →+ ℂ) (ha : ∀ j, ∃ C, ∀ t l, s t * ‖a j l‖ ≤ C * ‖A t l‖) (R : MvPolynomial J ℂ) (n : ℕ) :
    ∃ C, ∀ t, ∃ x, HasSum (fun l => φ l * R.eval (a · l) * exp (-‖A t l‖ ^ 2)) x ∧ ‖x‖ ≤ C * s t ^ n * exp (-m t) := by
  have s0 := fun t => Complex.ofReal_ne_zero.2 (h0 t).ne'
  have : ∀ f, Sym A s f → ∃ (Θ : T → ℂ) (C : ℝ), ∀ t, HasSum (fun l => φ l * (f t l * exp (-‖A t l‖ ^ 2))) (Θ t) ∧ ‖Θ t‖ ≤ C * (exp (-m t) / s t ^ d) := by
    intro f hf
    obtain ⟨C, hC⟩ := hf.bound h0 h1
    have b : ∀ t l, ‖φ l * (f t l * exp (-‖A t l‖ ^ 2))‖ ≤ w l * exp (C + (C + d) ^ 2 / 2) * (exp (-m t) / s t ^ d) := fun t l => by
      have := h0 t; have := w0 l
      by_cases z : φ l = 0
      · rw [z, zero_mul, norm_zero]; positivity
      obtain ⟨a, b⟩ := hw t l z
      rw [← le_div_iff₀ (by positivity)] at a
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
      calc _ ≤ w l * exp ‖A t l‖ ^ d / s t ^ d * (exp (C * (1 + ‖A t l‖)) * exp (-‖A t l‖ ^ 2)) := by
            gcongr; exacts [a.trans (by gcongr; linarith [add_one_le_exp ‖A t l‖]), hC t l]
        _ = w l / s t ^ d * exp (d * ‖A t l‖ + C * (1 + ‖A t l‖) + -‖A t l‖ ^ 2) := by rw [exp_add, exp_add, exp_nat_mul]; ring
        _ ≤ w l / s t ^ d * exp (C + (C + d) ^ 2 / 2 + -m t) := by gcongr _ * exp ?_; nlinarith [sq_nonneg (C + d - ‖A t l‖)]
        _ = _ := by rw [exp_add]; ring
    exact ⟨_, _, fun t => ⟨(((sw.mul_right _).mul_right _).of_norm_bounded (b t)).hasSum, tsum_of_norm_bounded ((sw.hasSum.mul_right _).mul_right _) (b t)⟩⟩
  choose! Θ C hΘ hC using this
  have step : ∀ f, Sym A s f → ∃ g, Sym A s g ∧ ∀ t, Θ f t = s t * Θ g t := fun f hf => by
    obtain h | ⟨ι, _, _, u, hu, h⟩ := kill
    · exact ⟨f, hf, by simp [h]⟩
    have : ∀ i, ∃ g, Sym A s g ∧ ∀ t, HasSum (fun l => φ (l + u i) * (f t l * exp (-‖A t l‖ ^ 2))) (Θ f t + s t * Θ g t) := fun i => by
      obtain ⟨g, hg, e⟩ := hf.shift h0 h1 (hu i)
      have sy := hg.add ((hf.add ((Sym.pow h0 h1 1).mul hg)).mul (.quot (hu i)))
      refine ⟨_, sy, fun t => (Equiv.addRight (-u i)).hasSum_iff.1 (((hΘ f hf t).add ((hΘ _ sy t).mul_left _)).congr_fun fun l => ?_)⟩
      have := s0 t
      simp only [Function.comp, Equiv.coe_addRight, neg_add_cancel_right, e, dq, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sub, Complex.exp_sub, Complex.exp_neg]
      field_simp; ring
    choose g g1 g2 using this
    have sy := (Sym.c (-(Fintype.card ι : ℂ)⁻¹)).mul (Finset.sum_induction (s := .univ) g (Sym A s) (fun _ _ => .add) (.c 0) fun i _ => g1 i)
    refine ⟨_, sy, fun t => ?_⟩
    have e := hasSum_sum (s := .univ) fun i _ => g2 i t
    simp only [← Finset.sum_mul, h, zero_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    rw [(hΘ _ sy t).unique (((hasSum_sum (s := .univ) fun i _ => hΘ _ (g1 i) t).mul_left (-(Fintype.card ι : ℂ)⁻¹)).congr_fun fun l => by
      simp only [Finset.sum_apply, ← Finset.sum_mul, ← Finset.mul_sum]; ring)]
    have : (Fintype.card ι : ℂ) ≠ 0 := by simp
    field_simp; linear_combination e.unique hasSum_zero
  obtain ⟨e, f, hf, ef⟩ : ∃ (e : ℕ) (f : _), Sym A s f ∧ ∀ t l, f t l = s t ^ e * R.eval (a · l) := by
    induction R using MvPolynomial.induction_on with
    | C x => exact ⟨0, _, .c x, by simp⟩
    | add _ _ x y =>
      obtain ⟨i, f, hf, x⟩ := x; obtain ⟨j, g, hg, y⟩ := y
      exact ⟨i + j, _, (hf.mul (.pow h0 h1 j)).add (hg.mul (.pow h0 h1 i)), fun t l => by simp only [x, y, map_add]; ring⟩
    | mul_X _ j x =>
      obtain ⟨i, f, hf, x⟩ := x; obtain ⟨C, h⟩ := ha j
      exact ⟨i + 1, _, hf.mul (.lin _ C h), fun t l => by simp only [x, map_mul, MvPolynomial.eval_X]; ring⟩
  obtain ⟨g, hg, eg⟩ : ∃ g, Sym A s g ∧ ∀ t, Θ f t = s t ^ (e + n + d) * Θ g t := by
    induction e + n + d with
    | zero => exact ⟨f, hf, by simp⟩
    | succ j ih => exact ih.elim fun g h => (step g h.1).imp fun g' h' => ⟨h'.1, fun t => by rw [h.2, h'.2]; ring⟩
  refine ⟨C g, fun t => ⟨_, ((hΘ f hf t).div_const (s t ^ e)).congr_fun fun l => by have := s0 t; rw [ef]; field_simp, ?_⟩⟩
  have := h0 t
  rw [eg, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg this.le]
  grw [hC g hg t]
  exact le_of_eq (by field_simp; ring)

end ArtinSoluble.L.Op.Th

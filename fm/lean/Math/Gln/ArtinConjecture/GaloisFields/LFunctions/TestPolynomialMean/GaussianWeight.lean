import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomialMean.StripHolomorphic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.TestPolynomialContourShift
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestStrip
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AsaiFamilyMasses

theorem gauss (N : ℕ) (c : ℝ) (hc : 0 ≤ c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
    (1 + |y|) ^ N * Real.exp (c * |y| - y ^ 2) ≤ C * (1 + |y|) ^ (-2 : ℝ) := by
  refine ⟨((N + 2).factorial : ℝ) * Real.exp (1 + (c + 1) ^ 2 / 4), by positivity, fun y => ?_⟩
  have h1 : (0 : ℝ) < 1 + |y| := by positivity
  have hf := Real.pow_div_factorial_le_exp (x := 1 + |y|) h1.le (N + 2)
  have hfp : (0 : ℝ) < ((N + 2).factorial : ℝ) := by positivity
  have hp : (1 + |y|) ^ (N + 2) ≤ ((N + 2).factorial : ℝ) * Real.exp (1 + |y|) := by
    rw [div_le_iff₀ hfp] at hf; linarith
  have hq : Real.exp (1 + |y|) * Real.exp (c * |y| - y ^ 2) ≤ Real.exp (1 + (c + 1) ^ 2 / 4) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (|y| - (c + 1) / 2), sq_abs y]
  have e : (1 + |y|) ^ (-2 : ℝ) = ((1 + |y|) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1.le, Real.rpow_natCast]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + |y|) ^ N * Real.exp (c * |y| - y ^ 2) * (1 + |y|) ^ 2
      = (1 + |y|) ^ (N + 2) * Real.exp (c * |y| - y ^ 2) := by ring
    _ ≤ ((N + 2).factorial : ℝ) * Real.exp (1 + |y|) * Real.exp (c * |y| - y ^ 2) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ ≤ ((N + 2).factorial : ℝ) * Real.exp (1 + (c + 1) ^ 2 / 4) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq hfp.le

theorem lin_le {m : ℕ} {κ B : ℝ} (hκ : 0 ≤ κ) {u : Fin m → ℂ} (hu : u ∈ strip m κ B) (a : Fin m) :
    ‖u a‖ ≤ (B + 1) * (1 + |(u a).im|) := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (u a)
  have h2 : |(u a).re| ≤ B := abs_le.2 ⟨by linarith [(hu a).1, (hu a).2, hκ], (hu a).2⟩
  have hB : 0 ≤ B := hκ.trans ((hu a).1.trans (hu a).2)
  nlinarith [abs_nonneg (u a).im]

theorem pair_le {m : ℕ} {κ B : ℝ} (hκ : 0 ≤ κ) {u : Fin m → ℂ} (hu : u ∈ strip m κ B) (a b : Fin m) (e : ℂ)
    (he : e = u a + u b ∨ e = u a - u b ∨ e = 1) :
    ‖e‖ ≤ (2 * (B + 1)) * (1 + |(u a).im|) * (1 + |(u b).im|) := by
  have hB : 0 ≤ B := hκ.trans ((hu a).1.trans (hu a).2)
  have qa : 1 ≤ 1 + |(u a).im| := by linarith [abs_nonneg (u a).im]
  have qb : 1 ≤ 1 + |(u b).im| := by linarith [abs_nonneg (u b).im]
  have ha := lin_le hκ hu a
  have hb := lin_le hκ hu b
  have k1 : (B + 1) * (1 + |(u a).im|) ≤ (B + 1) * (1 + |(u a).im|) * (1 + |(u b).im|) :=
    le_mul_of_one_le_right (by positivity) qb
  have k2 : (B + 1) * (1 + |(u b).im|) ≤ (B + 1) * (1 + |(u a).im|) * (1 + |(u b).im|) := by
    rw [mul_assoc, mul_comm (1 + |(u a).im|), ← mul_assoc]; exact le_mul_of_one_le_right (by positivity) qa
  have key : ‖u a‖ + ‖u b‖ ≤ (2 * (B + 1)) * (1 + |(u a).im|) * (1 + |(u b).im|) := by nlinarith
  rcases he with rfl | rfl | rfl
  · exact (norm_add_le _ _).trans key
  · exact (norm_sub_le _ _).trans key
  · simp only [norm_one]
    have : (1 : ℝ) ≤ 2 * (B + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this qa) qb

theorem norm_prod_prod_le_pow_mul_prod_pow {m : ℕ} (F : Fin m → Fin m → ℂ) (E : ℝ) (q : Fin m → ℝ) (hq : ∀ a, 0 ≤ q a) (hE : 0 ≤ E)
    (h : ∀ a b, ‖F a b‖ ≤ E * q a * q b) : ‖∏ a, ∏ b, F a b‖ ≤ E ^ (m * m) * ∏ a, q a ^ (2 * m) := by
  rw [norm_prod]
  calc ∏ a, ‖∏ b, F a b‖ = ∏ a, ∏ b, ‖F a b‖ := by simp [norm_prod]
    _ ≤ ∏ a, ∏ b, (E * q a * q b) := Finset.prod_le_prod₀ (fun a _ => Finset.prod_nonneg fun b _ => norm_nonneg _)
        fun a _ => Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => h a b
    _ = E ^ (m * m) * ∏ a, q a ^ (2 * m) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
        ring

theorem exp_re_le {m : ℕ} {κ B : ℝ} (hκ : 0 ≤ κ) (x : Fin m → ℂ) {u : Fin m → ℂ} (hu : u ∈ strip m κ B) :
    ‖exp (∑ a, (u a ^ 2 + x a * u a))‖ ≤
      Real.exp (∑ a, (B ^ 2 + ‖x a‖ * B)) * ∏ a, Real.exp (‖x a‖ * |(u a).im| - (u a).im ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← Finset.sum_add_distrib, re_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hB : 0 ≤ B := hκ.trans ((hu a).1.trans (hu a).2)
  have h1 : (u a ^ 2).re = (u a).re ^ 2 - (u a).im ^ 2 := by simp [sq]
  have h2 : (x a * u a).re ≤ ‖x a‖ * (B + |(u a).im|) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := Complex.norm_le_abs_re_add_abs_im (u a)
    have : |(u a).re| ≤ B := abs_le.2 ⟨by linarith [(hu a).1, (hu a).2, hκ], (hu a).2⟩
    linarith
  have h3 : (u a).re ^ 2 ≤ B ^ 2 := by
    have := (hu a).1; have := (hu a).2; nlinarith
  rw [add_re, h1]
  nlinarith [norm_nonneg (x a)]

theorem G0_bd {m : ℕ} {α : Type} [DecidableEq α] (π : Fin m → α) (x : Fin m → ℂ) {κ B : ℝ} (hκ : 0 ≤ κ) (hκB : κ ≤ B) :
    ∃ C : ℝ, ∀ u ∈ strip m κ B, ‖g0 x u * (∏ a, ∏ b, if a ≠ b ∧ π a = π b then u a - u b else 1)‖ ≤
      C * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
  choose Cg hCg0 hCg using fun a => gauss (4 * m) ‖x a‖ (norm_nonneg _)
  have hB : 0 ≤ B := hκ.trans hκB
  set E : ℝ := 2 * (B + 1) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨E ^ (m * m) * E ^ (m * m) * Real.exp (∑ a, (B ^ 2 + ‖x a‖ * B)) * ∏ a, Cg a, fun u hu => ?_⟩
  set q : Fin m → ℝ := fun a => 1 + |(u a).im| with hq
  have hq0 : ∀ a, 0 ≤ q a := fun a => by positivity
  have h1 : ‖∏ a, ∏ b, (if a ≤ b then u a + u b else 1 : ℂ)‖ ≤ E ^ (m * m) * ∏ a, q a ^ (2 * m) :=
    norm_prod_prod_le_pow_mul_prod_pow _ E q hq0 hE0 fun a b => pair_le hκ hu a b _ (by split_ifs <;> simp)
  have h2 : ‖∏ a, ∏ b, (if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖ ≤ E ^ (m * m) * ∏ a, q a ^ (2 * m) :=
    norm_prod_prod_le_pow_mul_prod_pow _ E q hq0 hE0 fun a b => pair_le hκ hu a b _ (by split_ifs <;> simp)
  have h3 := exp_re_le hκ x hu
  have hw : ∀ a, q a ^ (2 * m) * q a ^ (2 * m) * Real.exp (‖x a‖ * |(u a).im| - (u a).im ^ 2) ≤
      Cg a * (1 + |(u a).im|) ^ (-2 : ℝ) := fun a => by
    rw [← pow_add, show 2 * m + 2 * m = 4 * m by ring]; exact hCg a _
  have hP : ∏ a, (q a ^ (2 * m) * q a ^ (2 * m) * Real.exp (‖x a‖ * |(u a).im| - (u a).im ^ 2)) ≤
      ∏ a, (Cg a * (1 + |(u a).im|) ^ (-2 : ℝ)) :=
    Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => hw a
  unfold g0
  rw [norm_mul, norm_mul]
  calc ‖∏ a, ∏ b, (if a ≤ b then u a + u b else 1 : ℂ)‖ * ‖exp (∑ a, (u a ^ 2 + x a * u a))‖ *
        ‖∏ a, ∏ b, (if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖
      ≤ (E ^ (m * m) * ∏ a, q a ^ (2 * m)) *
          (Real.exp (∑ a, (B ^ 2 + ‖x a‖ * B)) * ∏ a, Real.exp (‖x a‖ * |(u a).im| - (u a).im ^ 2)) *
          (E ^ (m * m) * ∏ a, q a ^ (2 * m)) := by gcongr
    _ = E ^ (m * m) * E ^ (m * m) * Real.exp (∑ a, (B ^ 2 + ‖x a‖ * B)) *
          ∏ a, (q a ^ (2 * m) * q a ^ (2 * m) * Real.exp (‖x a‖ * |(u a).im| - (u a).im ^ 2)) := by
        simp only [Finset.prod_mul_distrib]; ring
    _ ≤ E ^ (m * m) * E ^ (m * m) * Real.exp (∑ a, (B ^ 2 + ‖x a‖ * B)) *
          ∏ a, (Cg a * (1 + |(u a).im|) ^ (-2 : ℝ)) := by gcongr
    _ = _ := by rw [Finset.prod_mul_distrib]; ring

theorem dprod {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (s : Finset ι) (f : ι → E → ℂ)
    (h : ∀ i, Differentiable ℂ (f i)) : Differentiable ℂ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have e : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; rw [Finset.prod_insert ha]
    rw [e]; exact (h a).mul ih

theorem G0_diff {m : ℕ} {α : Type} [DecidableEq α] (π : Fin m → α) (x : Fin m → ℂ) :
    Differentiable ℂ (fun u : Fin m → ℂ => g0 x u * (∏ a, ∏ b, if a ≠ b ∧ π a = π b then u a - u b else 1)) := by
  unfold g0
  have hA : Differentiable ℂ (fun u : Fin m → ℂ => ∏ a, ∏ b, (if a ≤ b then u a + u b else 1 : ℂ)) := by
    refine dprod _ _ fun a => dprod _ _ fun b => ?_
    by_cases h : a ≤ b
    · simp only [h, if_true]; fun_prop
    · simp only [h, if_false]; fun_prop
  have hD : Differentiable ℂ (fun u : Fin m → ℂ => ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)) := by
    refine dprod _ _ fun a => dprod _ _ fun b => ?_
    by_cases h : a ≠ b ∧ π a = π b
    · simp only [if_pos h]; fun_prop
    · simp only [if_neg h]; fun_prop
  exact (hA.mul (by fun_prop)).mul hD

end ArtinGaloisProofs.MeanTestStrip

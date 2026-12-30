import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncatedMean.AsaiConvergence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.InductionStep
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCutContour
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {β : Type} {m : ℕ}

def EqualIndexDifferenceProduct (π : Fin m → β) (u : Fin m → ℂ) : ℂ := ∏ a, ∏ b, if a ≠ b ∧ π a = π b then u a - u b else 1

theorem ite_diff (P : Prop) [Decidable P] {f g : (Fin m → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) : Differentiable ℂ (fun u => if P then f u else g u) := by
  by_cases h : P
  · simp only [h, if_true]; exact hf
  · simp only [h, if_false]; exact hg

theorem fprod_diff {ι : Type} (s : Finset ι) (F : ι → (Fin m → ℂ) → ℂ) (hF : ∀ i ∈ s, Differentiable ℂ (F i)) :
    Differentiable ℂ fun u => ∏ i ∈ s, F i u := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem differentiable_prod_prod_ite (P : Fin m → Fin m → Prop) [∀ a b, Decidable (P a b)]
    (F : Fin m → Fin m → (Fin m → ℂ) → ℂ) (hF : ∀ a b, Differentiable ℂ (F a b)) :
    Differentiable ℂ fun u => ∏ a, ∏ b, (if P a b then F a b u else 1) := by
  refine fprod_diff _ (fun a u => ∏ b, (if P a b then F a b u else 1)) fun a _ => ?_
  refine fprod_diff _ (fun b u => if P a b then F a b u else 1) fun b _ => ?_
  exact ite_diff _ (hF a b) (differentiable_const _)

theorem differentiable_gaussian_mul_differenceProduct (x : Fin m → ℂ) (π : Fin m → β) : Differentiable ℂ fun u => g0 x u * EqualIndexDifferenceProduct π u := by
  have h1 : Differentiable ℂ fun u : Fin m → ℂ => ∏ a, ∏ b, (if a ≤ b then u a + u b else 1) :=
    differentiable_prod_prod_ite (fun a b => a ≤ b) (fun a b u => u a + u b)
      fun a b => (differentiable_apply a).add (differentiable_apply b)
  have h2 : Differentiable ℂ fun u : Fin m → ℂ => EqualIndexDifferenceProduct π u :=
    differentiable_prod_prod_ite (fun a b => a ≠ b ∧ π a = π b) (fun a b u => u a - u b)
      fun a b => (differentiable_apply a).sub (differentiable_apply b)
  have h3 : Differentiable ℂ fun u : Fin m → ℂ => exp (∑ a, (u a ^ 2 + x a * u a)) :=
    (Differentiable.fun_sum fun a _ => ((differentiable_apply a).pow 2).add
      ((differentiable_apply a).const_mul (x a))).cexp
  exact (h1.mul h3).mul h2

theorem one_le_finset_prod_of_one_le_real (s : Finset (Fin m)) (f : Fin m → ℝ) (hf : ∀ c, 1 ≤ f c) : 1 ≤ ∏ c ∈ s, f c := by
  calc (1 : ℝ) = ∏ _c ∈ s, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun c _ => hf c

theorem single_le_prod_of_one_le_real (f : Fin m → ℝ) (hf : ∀ c, 1 ≤ f c) (a : Fin m) : f a ≤ ∏ c, f c := by
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ a)]
  have := one_le_finset_prod_of_one_le_real ((Finset.univ).erase a) f hf
  nlinarith [hf a]

theorem P_ge_one (u : Fin m → ℂ) : 1 ≤ ∏ c, (1 + |(u c).im|) :=
  one_le_finset_prod_of_one_le_real _ _ fun c => by linarith [abs_nonneg (u c).im]

theorem norm_le_P (u : Fin m → ℂ) {κ : ℝ} (hκ : 0 ≤ κ) (hu : ∀ a, |(u a).re| ≤ κ) (a : Fin m) :
    ‖u a‖ ≤ (κ + 1) * ∏ c, (1 + |(u c).im|) := by
  have h1 : ‖u a‖ ≤ |(u a).re| + |(u a).im| := Complex.norm_le_abs_re_add_abs_im _
  have h2 : (1 + |(u a).im|) ≤ ∏ c, (1 + |(u c).im|) :=
    single_le_prod_of_one_le_real (fun c => 1 + |(u c).im|) (fun c => by linarith [abs_nonneg (u c).im]) a
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ κ + 1)
  nlinarith [abs_nonneg (u a).im, hu a]

theorem pair_le (u : Fin m → ℂ) {κ : ℝ} (hκ : 0 ≤ κ) (hu : ∀ a, |(u a).re| ≤ κ) (P : Prop) [Decidable P]
    (a b : Fin m) (s : ℂ) (hs : ‖s‖ = 1) :
    ‖(if P then u a + s * u b else 1)‖ ≤ 2 * (κ + 1) * ∏ c, (1 + |(u c).im|) := by
  have hP := P_ge_one u
  split_ifs
  · calc ‖u a + s * u b‖ ≤ ‖u a‖ + ‖u b‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, hs, one_mul]
      _ ≤ _ := by linarith [norm_le_P u hκ hu a, norm_le_P u hκ hu b]
  · rw [norm_one]; nlinarith

theorem prod_pair_le (u : Fin m → ℂ) {κ : ℝ} (hκ : 0 ≤ κ) (hu : ∀ a, |(u a).re| ≤ κ)
    (P : Fin m → Fin m → Prop) [∀ a b, Decidable (P a b)] (s : ℂ) (hs : ‖s‖ = 1) :
    ‖∏ a, ∏ b, (if P a b then u a + s * u b else 1)‖ ≤ (2 * (κ + 1) * ∏ c, (1 + |(u c).im|)) ^ (m * m) := by
  rw [norm_prod]
  calc ∏ a, ‖∏ b, (if P a b then u a + s * u b else 1)‖
      ≤ ∏ _a : Fin m, (2 * (κ + 1) * ∏ c, (1 + |(u c).im|)) ^ m := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
        rw [norm_prod]
        calc ∏ b, ‖(if P a b then u a + s * u b else 1)‖
            ≤ ∏ _b : Fin m, 2 * (κ + 1) * ∏ c, (1 + |(u c).im|) :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ => pair_le u hκ hu _ a b s hs
          _ = _ := by simp
    _ = _ := by simp [← pow_mul]

theorem exp_le (x : Fin m → ℂ) (u : Fin m → ℂ) {κ : ℝ} (hu : ∀ a, |(u a).re| ≤ κ) :
    ‖exp (∑ a, (u a ^ 2 + x a * u a))‖ ≤
      Real.exp (∑ a, (κ ^ 2 + ‖x a‖ * κ)) * ∏ a, Real.exp (-(u a).im ^ 2 + ‖x a‖ * |(u a).im|) := by
  rw [norm_exp, ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
  refine Real.exp_le_exp.mpr ?_
  rw [re_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : (u a ^ 2).re = (u a).re ^ 2 - (u a).im ^ 2 := by rw [sq, mul_re]; ring
  have h2 : (x a * u a).re ≤ ‖x a‖ * (κ + |(u a).im|) := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hu a]))
      (norm_nonneg _)
  have h3 : (u a).re ^ 2 ≤ κ ^ 2 := by
    have := hu a
    nlinarith [abs_nonneg (u a).re, sq_abs (u a).re]
  rw [add_re, h1]
  nlinarith [norm_nonneg (x a)]

theorem norm_gaussian_mul_differenceProduct_le (x : Fin m → ℂ) (π : Fin m → β) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : Fin m → ℂ, (∀ a, |(u a).re| ≤ κ) →
      ‖g0 x u * EqualIndexDifferenceProduct π u‖ ≤ A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
  set N := m * m with hN
  choose Aa hAa0 hAa using fun a : Fin m => gauss_bd (2 * N + 2) ‖x a‖
  set C := (2 * (κ + 1)) ^ (2 * N) * Real.exp (∑ a, (κ ^ 2 + ‖x a‖ * κ))
  refine ⟨C * ∏ a, Aa a, mul_nonneg (by positivity) (Finset.prod_nonneg fun a _ => hAa0 a), fun u hu => ?_⟩
  set P := ∏ c, (1 + |(u c).im|) with hP
  have hP1 := P_ge_one u
  have hg : ‖∏ a, ∏ b, (if a ≤ b then u a + u b else 1)‖ ≤ (2 * (κ + 1) * P) ^ N := by
    have := prod_pair_le u hκ hu (fun a b => a ≤ b) 1 (by simp)
    simpa only [one_mul] using this
  have hd : ‖EqualIndexDifferenceProduct π u‖ ≤ (2 * (κ + 1) * P) ^ N := by
    have := prod_pair_le u hκ hu (fun a b => a ≠ b ∧ π a = π b) (-1) (by simp)
    unfold EqualIndexDifferenceProduct
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  have he := exp_le x u hu
  have hkey : ∀ a, (1 + |(u a).im|) ^ (2 * N) * Real.exp (-(u a).im ^ 2 + ‖x a‖ * |(u a).im|) ≤
      Aa a * (1 + |(u a).im|) ^ (-2 : ℝ) := by
    intro a
    have h1 := hAa a (u a).im
    have hpos : 0 < 1 + |(u a).im| := by positivity
    rw [Real.rpow_neg hpos.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (1 + |(u a).im|) ^ (2 * N) * Real.exp (-(u a).im ^ 2 + ‖x a‖ * |(u a).im|) * (1 + |(u a).im|) ^ 2
        = (1 + |(u a).im|) ^ (2 * N + 2) * Real.exp (-(u a).im ^ 2 + ‖x a‖ * |(u a).im|) := by ring
      _ ≤ Aa a := h1
  have hprod : P ^ (2 * N) * ∏ a, Real.exp (-(u a).im ^ 2 + ‖x a‖ * |(u a).im|) ≤
      (∏ a, Aa a) * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
    rw [hP, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => hkey a
  unfold g0
  rw [norm_mul, norm_mul]
  calc ‖∏ a, ∏ b, (if a ≤ b then u a + u b else 1)‖ * ‖exp (∑ a, (u a ^ 2 + x a * u a))‖ * ‖EqualIndexDifferenceProduct π u‖
      ≤ (2 * (κ + 1) * P) ^ N * (Real.exp (∑ a, (κ ^ 2 + ‖x a‖ * κ)) *
          ∏ a, Real.exp (-(u a).im ^ 2 + ‖x a‖ * |(u a).im|)) * (2 * (κ + 1) * P) ^ N := by
        gcongr
    _ = C * (P ^ (2 * N) * ∏ a, Real.exp (-(u a).im ^ 2 + ‖x a‖ * |(u a).im|)) := by
        simp only [C]; rw [mul_pow (2 * (κ + 1)) P N]; ring
    _ ≤ C * ((∏ a, Aa a) * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring

end ArtinGaloisProofs.MeanCutContour

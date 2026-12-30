import Mathlib
noncomputable section
namespace ArtinSoluble.X.Fr.Coef
open Complex Filter Topology Asymptotics MeasureTheory
variable {P : Type}

def ExponentialType (w : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ f =O[𝓟 {z | 0 ≤ z.re}] fun z => exp z ^ w}
  zero_mem' := ⟨differentiable_const _, isBigO_zero _ _⟩
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.const_smul_left c⟩

theorem exp_mem {a : ℝ} {w : ℕ} (h : a ≤ w) (b : ℂ) : (fun z => b * exp (a * z)) ∈ ExponentialType w :=
  ⟨by fun_prop, isBigO_principal.2 ⟨‖b‖, fun z (k : 0 ≤ z.re) => by
    rw [norm_mul, norm_pow, norm_exp, norm_exp, ← Real.exp_nat_mul, re_ofReal_mul]; gcongr⟩⟩

theorem const_mem (w : ℕ) (b : ℂ) : (fun _ => b) ∈ ExponentialType w := by simpa using exp_mem w.cast_nonneg b

instance : SetLike.GradedMonoid ExponentialType where
  one_mem := const_mem 0 1
  mul_mem _ _ _ _ h k := ⟨h.1.mul k.1, (h.2.mul k.2).congr_right fun _ => (pow_add ..).symm⟩

def ev (F : (P →₀ ℕ) →₀ ℂ) (a : P → ℂ) : ℂ := ∑ μ ∈ F.support, F μ * μ.prod fun p k => a p ^ k

theorem bernstein {F : (P →₀ ℕ) →₀ ℂ} {w : P → ℕ} {D : ℕ} (hD : ∀ μ ∈ F.support, ∑ p ∈ μ.support, μ p * w p ≤ D) {γ : P → ℂ → ℂ} (h : ∀ p, γ p ∈ ExponentialType (w p))
    {M : ℝ} (hM : ∀ t : ℝ, ‖ev F (γ · (t * I))‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.re) : ‖ev F (γ · z)‖ ≤ M * ‖exp z‖ ^ D := by
  have mono {a} (l : a ≤ D) : ExponentialType a ≤ ExponentialType D := fun f h => by
    simpa [l] using SetLike.mul_mem_graded (A := ExponentialType) (gj := 1) h (const_mem (D - a) 1)
  obtain ⟨d, o⟩ : (fun z => ev F (γ · z)) ∈ ExponentialType D := by
    convert (ExponentialType D).sum_smul_mem F fun μ m => mono (hD μ m) (SetLike.prod_pow_mem_graded ExponentialType w γ μ (F := μ.support) fun p _ => h p) using 1
    ext; simp [ev, Finsupp.prod]
  obtain ⟨B, o⟩ := isBigO_principal.1 o
  have e (a z : ℂ) (B) : ‖a / exp z ^ D‖ ≤ B ↔ ‖a‖ ≤ B * ‖exp z ^ D‖ := by rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (by simp))]
  rw [← norm_pow, ← e]; simp only [← e] at o
  exact PhragmenLindelof.right_half_plane_of_bounded_on_real (f := fun z => ev F (γ · z) / exp z ^ D) (d.fun_div (by fun_prop) (by simp)).diffContOnCl
    ⟨0, two_pos, 0, .of_bound B (mem_inf_of_right fun z (h : 0 < z.re) => by simpa using o z h.le)⟩
    ⟨B, eventually_map.2 ((eventually_ge_atTop 0).mono fun x h => o x h)⟩ (by simpa) hz

theorem cauchy {F : (P →₀ ℕ) →₀ ℂ} {M : ℝ} (h : ∀ a : P → Circle, ‖ev F (a ·)‖ ≤ M) (μ) : ‖F μ‖ ≤ M := by
  classical
  let χ (μ : P →₀ ℕ) (a : P → Circle) : ℂ := μ.prod fun p k => (a p : ℂ) ^ k
  have c (μ) : Continuous (χ μ) := by simp only [χ, Finsupp.prod]; fun_prop
  have one (a) : ‖χ μ a‖ = 1 := by simp [χ, Finsupp.prod, Circle.norm_coe]
  have ne (a) : χ μ a ≠ 0 := norm_ne_zero_iff.1 (by simp [one])
  have mul (μ a b) : χ μ (a * b) = χ μ a * χ μ b := by simp [χ, mul_pow]
  have sg (μ p z) : χ μ (Pi.mulSingle p z) = z ^ μ p := (Finsupp.prod_eq_single p (by simp +contextual) (by simp)).trans (by simp)
  let _ : MeasurableSpace (P → Circle) := borel _
  have _ : BorelSpace (P → Circle) := ⟨rfl⟩
  obtain ⟨m, _, _⟩ : ∃ m : Measure (P → Circle), IsProbabilityMeasure m ∧ m.IsMulLeftInvariant := ⟨.haarMeasure ⊤, ⟨Measure.haarMeasure_self⟩, inferInstance⟩
  have le := norm_integral_le_of_norm_le_const (μ := m) (C := M) (f := fun a => ∑ ν ∈ F.support, F ν * (χ ν a / χ μ a)) (.of_forall fun a => by
    simp only [← mul_div_assoc, ← Finset.sum_div, norm_div, one, div_one]; exact h a)
  rw [integral_finsetSum, Finset.sum_eq_single μ] at le
  · simpa [ne] using le
  · intro ν _ n
    obtain ⟨p, n⟩ := DFunLike.ne_iff.1 n
    have e := integral_mul_left_eq_self (μ := m) (fun a => χ ν a / χ μ a) (Pi.mulSingle p (Circle.exp (Real.pi / (ν p - μ p))))
    simp only [mul, mul_div_mul_comm, integral_const_mul, sg, Circle.coe_exp, ← exp_nat_mul, ← exp_sub, ← sub_mul] at e ⊢
    push_cast at e
    rw [← mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.2 (Nat.cast_injective.ne n)), exp_pi_mul_I] at e
    linear_combination -F ν / 2 * e
  · simp +contextual
  · exact fun ν _ => (continuous_const.mul ((c ν).div (c μ) ne)).integrable_of_hasCompactSupport (.of_compactSpace _)

open ZMod in
theorem torus (N : ℕ) [NeZero N] (n : ℕ) (hN : N = 2 * n + 1) : ∃ ε > (0 : ℝ), ∀ y : ℤ → ℂ, (∀ m ≠ 0, m.natAbs ≤ n → ‖y m‖ < ε) → ∃ θ : ZMod N → ℂ, ∑ j, θ j = 0 ∧
    (∀ j, |(θ j).re| ≤ 1) ∧ ((∀ m, y (-m) = y m) → ∀ j, θ (-j) = -θ j) ∧ ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ n → ∑ j, exp (m * θ j) = y m := by
  have odd (k : ZMod N) : (-k).valMinAbs = -k.valMinAbs := valMinAbs_neg_of_ne_half (by omega)
  let E (m : ℤ) (z : ℂ) := if m = 0 then z else (exp (m * z) - 1) / m
  have dE (m) : HasStrictDerivAt (E m) 1 0 := by
    by_cases h : m = 0 <;> simp only [E, h, if_true, if_false]
    · exact hasStrictDerivAt_id _
    · exact ((((hasStrictDerivAt_id (0 : ℂ)).const_mul (m : ℂ)).cexp.sub (hasStrictDerivAt_const _ 1)).div_const (m : ℂ)).congr_deriv (by simp [h])
  let Φ (θ : ZMod N → ℂ) (k : ZMod N) := ∑ j, stdAddChar (-(j * k)) * E k.valMinAbs (θ j)
  let S (θ : ZMod N → ℂ) (j) := -θ (-j)
  have sym (θ) : Φ (S θ) = S (Φ θ) := funext fun k => by
    refine (Fintype.sum_equiv (.neg _) _ _ fun j => ?_).trans (Finset.sum_neg_distrib _)
    by_cases h : k = 0 <;> simp [S, E, odd, h, div_neg]
  have d : HasStrictFDerivAt Φ (dft (N := N) (E := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap 0 := hasStrictFDerivAt_pi'' fun k =>
    (HasStrictFDerivAt.fun_sum fun j _ => ((dE k.valMinAbs).comp_hasStrictFDerivAt_of_eq _ (hasStrictFDerivAt_apply (𝕜 := ℂ) j (0 : ZMod N → ℂ)) rfl).const_mul
      (stdAddChar (-(j * k)))).congr_fderiv (ContinuousLinearMap.ext fun θ => by simp [dft_apply])
  have tS : Tendsto S (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (funext fun _ => neg_zero)
  have H : ∀ᶠ y in 𝓝 (Φ 0), ∃ θ, Φ θ = y ∧ ‖θ‖ ≤ 1 ∧ (S y = y → S θ = θ) := by
    rw [← d.map_nhds_eq_of_equiv, eventually_map]
    filter_upwards [d.eventually_left_inverse, tS.eventually d.eventually_left_inverse, tendsto_norm_zero.eventually_le_const one_pos] with θ a b c
    exact ⟨θ, rfl, c, fun e => by rw [← b, sym, e, a]⟩
  rw [show Φ 0 = 0 by ext; simp [Φ, E]] at H
  obtain ⟨ε, ε0, H⟩ := Metric.eventually_nhds_iff.1 H
  refine ⟨ε, ε0, fun y hy => ?_⟩
  obtain ⟨θ, e, le, s⟩ := @H (fun k => y k.valMinAbs / k.valMinAbs) <| (dist_pi_lt_iff ε0).2 fun k => by
    by_cases h : k.valMinAbs = 0
    · simpa [h]
    rw [Pi.zero_apply, dist_zero_right, norm_div, norm_intCast]
    exact (div_le_self (norm_nonneg _) (mod_cast Int.one_le_abs h)).trans_lt (hy _ h (k.natAbs_valMinAbs_le.trans (by omega)))
  have o : Function.Odd fun j : ZMod N => 2 * Real.pi * I * j.valMinAbs / N := fun j => by simp [odd, neg_div]
  refine ⟨fun j => θ j - 2 * Real.pi * I * j.valMinAbs / N, ?_, fun j => by simpa using (abs_re_le_norm _).trans ((norm_le_pi_norm θ j).trans le), fun h j => ?_, fun m m0 l => ?_⟩
  · rw [Finset.sum_sub_distrib, o.sum_eq_zero]; simpa [Φ, E] using congrFun e 0
  · have : -θ (-j) = θ j := congrFun (s (by simp [S, odd, h, div_neg])) j
    linear_combination -this - o j
  have v : (m : ZMod N).valMinAbs = m := (valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
  have z := AddChar.sum_mulShift (-m : ZMod N) (isPrimitive_stdAddChar N)
  rw [if_neg (by rwa [neg_eq_zero, ← valMinAbs_eq_zero, v])] at z
  simp only [mul_neg, Nat.cast_zero] at z
  replace e := congrFun e m
  simp only [Φ, E, v, if_neg m0, ← mul_div_assoc, ← Finset.sum_div, div_left_inj' ((Int.cast_ne_zero (α := ℂ)).2 m0), mul_sub, mul_one, Finset.sum_sub_distrib, z, sub_zero] at e
  refine .trans (Finset.sum_congr rfl fun j _ => ?_) e
  rw [show -(j * m) = (-(j.valMinAbs * m) : ℤ) by simp, stdAddChar_coe, ← exp_add]
  congr 1; push_cast; ring

end ArtinSoluble.X.Fr.Coef

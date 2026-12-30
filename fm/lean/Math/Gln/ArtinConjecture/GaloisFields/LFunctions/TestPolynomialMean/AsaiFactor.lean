import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomialMean.GaussianWeight
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestStrip
open ArtinGalois.AW ArtinGalois.AW.Places

theorem IsSeparatelyHolomorphicOnStrip.add {m : ℕ} {a b : ℝ} {Ψ Φ : (Fin m → ℂ) → ℂ} (h1 : IsSeparatelyHolomorphicOnStrip a b Ψ) (h2 : IsSeparatelyHolomorphicOnStrip a b Φ) :
    IsSeparatelyHolomorphicOnStrip a b (fun u => Ψ u + Φ u) :=
  ⟨h1.1.add h2.1, fun u hu j => (h1.2 u hu j).add (h2.2 u hu j)⟩

theorem IsSeparatelyHolomorphicOnStrip.const_mul {m : ℕ} {a b : ℝ} {Ψ : (Fin m → ℂ) → ℂ} (c : ℂ) (h1 : IsSeparatelyHolomorphicOnStrip a b Ψ) : IsSeparatelyHolomorphicOnStrip a b (fun u => c * Ψ u) :=
  ⟨continuousOn_const.mul h1.1, fun u hu j => (h1.2 u hu j).const_mul c⟩

theorem IsSeparatelyHolomorphicOnStrip.div_const {m : ℕ} {a b : ℝ} {Ψ : (Fin m → ℂ) → ℂ} (c : ℂ) (h1 : IsSeparatelyHolomorphicOnStrip a b Ψ) : IsSeparatelyHolomorphicOnStrip a b (fun u => Ψ u / c) :=
  ⟨h1.1.div_const c, fun u hu j => (h1.2 u hu j).div_const c⟩

section gen
variable {B : Places}

theorem continuous_norm_cpow_neg (p : B.P) (hp : 1 ≤ nm p) : Continuous fun z : ℂ => (nm p : ℂ) ^ (-z) :=
  continuous_neg.const_cpow (Or.inl (by exact_mod_cast (show nm p ≠ 0 by omega)))

theorem differentiable_norm_cpow_neg (p : B.P) (hp : 1 ≤ nm p) : Differentiable ℂ fun z : ℂ => (nm p : ℂ) ^ (-z) :=
  fun z => (differentiable_neg z).const_cpow (Or.inl (by exact_mod_cast (show nm p ≠ 0 by omega)))

theorem norm_primeNorm_cpow_neg_le (p : B.P) (hp : 1 ≤ nm p) {x : ℝ} {z : ℂ} (h : x ≤ z.re) : ‖(nm p : ℂ) ^ (-z)‖ ≤ (nm p : ℝ) ^ (-x) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by linarith)

theorem sum_shift_apply {m : ℕ} (d : Fin m → B.P → ℂ) (u : Fin m → ℂ) (p : B.P) :
    (∑ a, sh (d a) (u a)) p = ∑ a, d a p * (nm p : ℂ) ^ (-u a) := by
  simp [Finset.sum_apply, sh]

theorem continuous_shiftSum {m : ℕ} (d : Fin m → B.P → ℂ) (p : B.P) (hp : 1 ≤ nm p) :
    Continuous fun u : Fin m → ℂ => ∑ a, d a p * (nm p : ℂ) ^ (-u a) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul ((continuous_norm_cpow_neg p hp).comp (continuous_apply a))

theorem app_d {m : ℕ} (u : Fin m → ℂ) (j a : Fin m) : Differentiable ℂ fun w : ℂ => Function.update u j w a := by
  by_cases h : a = j
  · subst h; simpa using differentiable_id
  · simp [Function.update_of_ne h]

theorem differentiable_shiftSum_update {m : ℕ} (d : Fin m → B.P → ℂ) (p : B.P) (hp : 1 ≤ nm p) (u : Fin m → ℂ) (j : Fin m) :
    Differentiable ℂ fun w : ℂ => ∑ a, d a p * (nm p : ℂ) ^ (-(Function.update u j w) a) := by
  have : ∀ a, Differentiable ℂ fun w : ℂ => d a p * (nm p : ℂ) ^ (-(Function.update u j w) a) := fun a =>
    (differentiable_const _).mul ((differentiable_norm_cpow_neg p hp).comp (app_d u j a))
  intro w
  exact (Differentiable.fun_sum (fun a _ => this a)) w

theorem norm_sum_mul_primeNorm_cpow_le_of_mem_strip {m : ℕ} (d : Fin m → B.P → ℂ) {K ϑ κ Bb : ℝ} (hd : ∀ a p, ‖d a p‖ ≤ K * (nm p : ℝ) ^ (-ϑ))
    (p : B.P) (hp : 1 ≤ nm p) {u : Fin m → ℂ} (hu : u ∈ strip m κ Bb) :
    ‖∑ a, d a p * (nm p : ℂ) ^ (-u a)‖ ≤ m * K * (nm p : ℝ) ^ (-ϑ - κ) := by
  have hn : (0 : ℝ) < nm p := by exact_mod_cast (show 0 < nm p by omega)
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a ∈ Finset.univ, ‖d a p * (nm p : ℂ) ^ (-u a)‖ ≤ K * (nm p : ℝ) ^ (-ϑ - κ) := fun a _ => by
    rw [norm_mul, sub_eq_add_neg, Real.rpow_add hn, ← mul_assoc]
    exact mul_le_mul (hd a p) (norm_primeNorm_cpow_neg_le p hp (hu a).1) (norm_nonneg _)
      ((norm_nonneg _).trans (hd a p))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

theorem pairFactor_shiftSum_holomorphic_bounded {m : ℕ} (d : Fin m → B.P → ℂ) (J : B.P → ℂ) {K K' ϑ c κ Bb : ℝ} (hnm : ∀ p : B.P, 1 ≤ nm p)
    (hbar : ∀ p : B.P, nm (bar p) = nm p) (hd : ∀ a p, ‖d a p‖ ≤ K * (nm p : ℝ) ^ (-ϑ))
    (hJ : ∀ p, ‖J p‖ ≤ K' * (nm p : ℝ) ^ c) (hs : Summable fun p : B.P => (nm p : ℝ) ^ (-ϑ - κ + c)) :
    IsSeparatelyHolomorphicOnStrip κ Bb (fun u => D (∑ a, sh (d a) (u a)) J) ∧
      ∃ CD : ℝ, ∀ u ∈ strip m κ Bb, ‖D (∑ a, sh (d a) (u a)) J‖ ≤ CD := by
  have hn : ∀ p : B.P, (0 : ℝ) < nm p := fun p => by exact_mod_cast (show 0 < nm p by have := hnm p; omega)
  set v : B.P → ℝ := fun p => (m * K * K') * (nm p : ℝ) ^ (-ϑ - κ + c) with hv
  have hvs : Summable v := hs.mul_left _
  have hb : ∀ p, ∀ u ∈ strip m κ Bb, ‖(∑ a, d a p * (nm p : ℂ) ^ (-u a)) * J (bar p)‖ ≤ v p := by
    intro p u hu
    rw [norm_mul]
    have h1 := norm_sum_mul_primeNorm_cpow_le_of_mem_strip d hd p (hnm p) hu
    have h2 := hJ (bar p)
    rw [hbar] at h2
    have e : (m * K * K') * (nm p : ℝ) ^ (-ϑ - κ + c) = (m * K * (nm p : ℝ) ^ (-ϑ - κ)) * (K' * (nm p : ℝ) ^ c) := by
      rw [Real.rpow_add (hn p)]; ring
    show _ ≤ (m * K * K') * (nm p : ℝ) ^ (-ϑ - κ + c)
    rw [e]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hsh : IsSeparatelyHolomorphicOnStrip κ Bb (fun u : Fin m → ℂ => ∑' p, (∑ a, d a p * (nm p : ℂ) ^ (-u a)) * J (bar p)) :=
    IsSeparatelyHolomorphicOnStrip.tsum hvs (fun p => (continuous_shiftSum d p (hnm p)).mul continuous_const)
      (fun p u j => (differentiable_shiftSum_update d p (hnm p) u j).mul (differentiable_const _)) hb
  have e : (fun u : Fin m → ℂ => D (∑ a, sh (d a) (u a)) J) =
      fun u => exp (∑' p, (∑ a, d a p * (nm p : ℂ) ^ (-u a)) * J (bar p)) := by
    funext u; simp only [D, pr, sum_shift_apply]
  have e' : ∀ u : Fin m → ℂ, D (∑ a, sh (d a) (u a)) J =
      exp (∑' p, (∑ a, d a p * (nm p : ℂ) ^ (-u a)) * J (bar p)) := fun u => congrFun e u
  rw [e]
  refine ⟨hsh.cexp, Real.exp (∑' p, v p), fun u hu => ?_⟩
  rw [e' u, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  exact tsum_of_norm_bounded hvs.hasSum fun p => hb p u hu

theorem mu_le (p : B.P) : ‖mu p‖ ≤ 1 := by unfold mu; split_ifs <;> simp

theorem one_le_norm_sqrt_deg (p : B.P) : 1 ≤ ‖((Real.sqrt (deg p) : ℝ) : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have : (1 : ℝ) ≤ deg p := by unfold deg; exact_mod_cast p.1.2.2.pos
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ _ := Real.sqrt_le_sqrt this

end gen
section genB
variable {B : Base}
theorem Apart {m : ℕ} (d : Fin m → B.P → ℂ) (cc : ℤˣ) {K ϑ κ Bb : ℝ} (hnm : ∀ p : B.P, 1 ≤ nm p)
    (hbar : ∀ p : B.P, nm (bar p) = nm p) (hd : ∀ a p, ‖d a p‖ ≤ K * (nm p : ℝ) ^ (-ϑ))
    (hs1 : Summable fun p : B.P => (nm p : ℝ) ^ (-ϑ - κ))
    (hs2 : Summable fun p : B.P => (nm p : ℝ) ^ ((-ϑ - κ) + (-ϑ - κ))) :
    IsSeparatelyHolomorphicOnStrip κ Bb (fun u => ArtinGalois.AsaiFamilyMasses.Apm cc (∑ a, sh (d a) (u a))) ∧
      ∃ CA : ℝ, ∀ u ∈ strip m κ Bb, ‖ArtinGalois.AsaiFamilyMasses.Apm cc (∑ a, sh (d a) (u a))‖ ≤ CA := by
  have hn : ∀ p : B.P, (0 : ℝ) < nm p := fun p => by exact_mod_cast (show 0 < nm p by have := hnm p; omega)
  set v1 : B.P → ℝ := fun p => (m * K) * (nm p : ℝ) ^ (-ϑ - κ) with hv1
  set v2 : B.P → ℝ := fun p => (m * K) * (m * K) * (nm p : ℝ) ^ ((-ϑ - κ) + (-ϑ - κ)) with hv2
  have hs1' : Summable v1 := hs1.mul_left _
  have hs2' : Summable v2 := hs2.mul_left _
  have hb1 : ∀ p, ∀ u ∈ strip m κ Bb,
      ‖mu p * (∑ a, d a p * (nm p : ℂ) ^ (-u a)) / ((Real.sqrt (deg p) : ℝ) : ℂ)‖ ≤ v1 p := by
    intro p u hu
    rw [norm_div, norm_mul, div_le_iff₀ (lt_of_lt_of_le one_pos (one_le_norm_sqrt_deg p))]
    have h1 := norm_sum_mul_primeNorm_cpow_le_of_mem_strip d hd p (hnm p) hu
    have h0 : 0 ≤ v1 p := (norm_nonneg _).trans h1
    calc ‖mu p‖ * ‖∑ a, d a p * (nm p : ℂ) ^ (-u a)‖ ≤ 1 * v1 p :=
          mul_le_mul (mu_le p) h1 (norm_nonneg _) zero_le_one
      _ ≤ v1 p * ‖((Real.sqrt (deg p) : ℝ) : ℂ)‖ := by rw [one_mul]; exact le_mul_of_one_le_right h0 (one_le_norm_sqrt_deg p)
  have hb2 : ∀ p, ∀ u ∈ strip m κ Bb, ‖(∑ a, d a p * (nm p : ℂ) ^ (-u a)) *
      (∑ a, d a (bar p) * (nm (bar p) : ℂ) ^ (-u a))‖ ≤ v2 p := by
    intro p u hu
    rw [norm_mul]
    have h1 := norm_sum_mul_primeNorm_cpow_le_of_mem_strip d hd p (hnm p) hu
    have h2 : ‖∑ a, d a (bar p) * (nm (bar p) : ℂ) ^ (-u a)‖ ≤ m * K * (nm p : ℝ) ^ (-ϑ - κ) :=
      (norm_sum_mul_primeNorm_cpow_le_of_mem_strip d hd (bar p) (hnm (bar p)) hu).trans (le_of_eq (by rw [hbar]))
    show _ ≤ (m * K) * (m * K) * (nm p : ℝ) ^ ((-ϑ - κ) + (-ϑ - κ))
    rw [Real.rpow_add (hn p)]
    calc _ ≤ (m * K * (nm p : ℝ) ^ (-ϑ - κ)) * (m * K * (nm p : ℝ) ^ (-ϑ - κ)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = (m * K) * (m * K) * ((nm p : ℝ) ^ (-ϑ - κ) * (nm p : ℝ) ^ (-ϑ - κ)) := by ring
  have hA1 : IsSeparatelyHolomorphicOnStrip κ Bb (fun u : Fin m → ℂ =>
      ∑' p, mu p * (∑ a, d a p * (nm p : ℂ) ^ (-u a)) / ((Real.sqrt (deg p) : ℝ) : ℂ)) :=
    IsSeparatelyHolomorphicOnStrip.tsum hs1' (fun p => (continuous_const.mul (continuous_shiftSum d p (hnm p))).div_const _)
      (fun p u j => ((differentiable_const _).mul (differentiable_shiftSum_update d p (hnm p) u j)).div_const _) hb1
  have hA2 : IsSeparatelyHolomorphicOnStrip κ Bb (fun u : Fin m → ℂ => ∑' p, (∑ a, d a p * (nm p : ℂ) ^ (-u a)) *
      (∑ a, d a (bar p) * (nm (bar p) : ℂ) ^ (-u a))) :=
    IsSeparatelyHolomorphicOnStrip.tsum hs2' (fun p => (continuous_shiftSum d p (hnm p)).mul (continuous_shiftSum d (bar p) (hnm (bar p))))
      (fun p u j => (differentiable_shiftSum_update d p (hnm p) u j).mul (differentiable_shiftSum_update d (bar p) (hnm (bar p)) u j)) hb2
  have e : ∀ u : Fin m → ℂ, ArtinGalois.AsaiFamilyMasses.Apm cc (∑ a, sh (d a) (u a)) =
      exp (((cc : ℤ) : ℂ) * (∑' p, mu p * (∑ a, d a p * (nm p : ℂ) ^ (-u a)) / ((Real.sqrt (deg p) : ℝ) : ℂ)) +
        (∑' p, (∑ a, d a p * (nm p : ℂ) ^ (-u a)) * (∑ a, d a (bar p) * (nm (bar p) : ℂ) ^ (-u a))) / 2) := by
    intro u; simp only [ArtinGalois.AsaiFamilyMasses.Apm, pr, sum_shift_apply, mul_div_assoc]
  refine ⟨?_, Real.exp (‖((cc : ℤ) : ℂ)‖ * ∑' p, v1 p + (∑' p, v2 p) / 2), fun u hu => ?_⟩
  · have h := ((hA1.const_mul (((cc : ℤ) : ℂ))).add (hA2.div_const 2)).cexp
    refine ⟨?_, ?_⟩
    · exact h.1.congr fun u _ => e u
    · intro u hu j
      exact (h.2 u hu j).congr fun w _ => e _
  · rw [e u, Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_))
    rw [norm_mul, norm_div]
    have t1 := tsum_of_norm_bounded hs1'.hasSum fun p => hb1 p u hu
    have t2 := tsum_of_norm_bounded hs2'.hasSum fun p => hb2 p u hu
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    gcongr

end genB
end ArtinGaloisProofs.MeanTestStrip

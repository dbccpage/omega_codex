import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Metric

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
open Matrix Filter Topology
open Complex (re im)
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] {τ τ' : Matrix n n ℂ}

theorem realTheta_eq_tsum (τ : Matrix n n ℂ) (y : n ⊕ n → ℝ) :
    realTheta τ y = ∑' m : n → ℤ, letI v := Int.cast ∘ m - y ∘ .inr
      gaussian (τ.map im) v *
        e (v ⬝ᵥ τ.map re *ᵥ v / 2 + (v ⬝ᵥ y ∘ .inl + y ∘ .inr ⬝ᵥ y ∘ .inl / 2) : ℝ) := by
  refine tsum_congr fun m => ?_
  rw [Complex.ofReal_add, e_add, e_add, ← mul_assoc, ← e_quadratic]
  congr 2
  · simp
  · simp [dotProduct, add_mul, Finset.sum_add_distrib, Finset.sum_div, div_mul_eq_mul_div]

theorem eq_of_eq_on_awayInt {ι X : Type*} [TopologicalSpace X] [T2Space X] {f g : (ι → ℚ_[p]) → X}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ r : ι → ℚ, (∀ i, r i / 2 ∈ awayInt p) → f (fun i => r i) = g fun i => r i) (y : ι → ℚ_[p]) :
    f y = g y := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let r (j : ℕ) (i : ι) : ℚ := 2 * p ^ j * fract (y i / (2 * p ^ j) : ℚ_[p])
  have hr : Tendsto (fun j i => (r j i : ℚ_[p])) atTop (𝓝 y) := tendsto_pi_nhds.2 fun i => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun j => ‖2 * (p : ℚ_[p]) ^ j‖) (fun _ => norm_nonneg _) (fun j => ?_) ?_
    · refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (norm_nonneg _) (norm_sub_fract (y i / (2 * p ^ j) : ℚ_[p])))
      rw [← norm_mul, norm_sub_rev, mul_sub, mul_div_cancel₀ _ (by simp [hp])]
      simp [r]
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).const_mul 2).norm
  refine tendsto_nhds_unique (((hf.tendsto y).comp hr).congr fun j => h _ fun i => ?_) ((hg.tendsto y).comp hr)
  simpa [r, mul_assoc] using mul_mem (pow_mem (natCast_mem _ p) j) (fract_mem (y i / (2 * p ^ j) : ℚ_[p]))

@[fun_prop] theorem continuous_theta (τ : Matrix n n ℂ) : Continuous (theta (p := p) τ) :=
  (isLocallyConstant_theta τ).continuous

variable [DecidableEq n]

def meanSquare (τ : Matrix n n ℂ) : ℝ := (√((2 : ℝ) • τ.map im).det)⁻¹

def weight (τ : Matrix n n ℂ) (w : n ⊕ n → ℝ) : ℝ := Real.exp (-(Real.pi / 2 * lengthSq τ w))

theorem meanSquare_pos (hτ : τ ∈ upperHalfSpace n) : 0 < meanSquare τ :=
  inv_pos.2 (Real.sqrt_pos.2 (hτ.2.smul two_pos).det_pos)

theorem weight_pos (τ : Matrix n n ℂ) (w : n ⊕ n → ℝ) : 0 < weight τ w := Real.exp_pos _

theorem gaussian_smul_metric (t : ℝ) (w : n ⊕ n → ℝ) :
    gaussian (t • metric τ) w = Real.exp (-(Real.pi * t * lengthSq τ w)) := by
  simp [gaussian, lengthSq, smul_mulVec, mul_assoc]

theorem summable_weight (hτ : τ ∈ upperHalfSpace n) (a : n ⊕ n → ℝ) :
    Summable fun m : n ⊕ n → ℤ => weight τ (Int.cast ∘ m + a) :=
  ((isPositive_of_posDef ((posDef_metric hτ).smul (inv_pos.2 (two_pos (α := ℝ))))).summable a).congr
    fun _ => gaussian_smul_metric _ _

theorem hasSum_realTheta_mul_conj (hτ : τ ∈ upperHalfSpace n) (y z : n ⊕ n → ℝ) :
    HasSum (fun m : n ⊕ n → ℤ => meanSquare τ * (weight τ (Int.cast ∘ m + (y - z)) *
        e ((splitForm (Int.cast ∘ m) + pairing (Int.cast ∘ m) (y + z) + pairing y z) / 2 : ℝ)))
      (realTheta τ y * conj (realTheta τ z)) := by
  have hs (a : n → ℝ) (t : (n → ℤ) → ℝ) :
      Summable fun m => ‖gaussian (τ.map im) (Int.cast ∘ m - a) * e (t m)‖ := by
    simpa only [norm_gaussian_mul_e, sub_eq_add_neg] using (isPositive_of_posDef hτ.2).summable (-a)
  have hw (t : (n ⊕ n → ℤ) → ℝ) :
      Summable fun m => meanSquare τ * (weight τ (Int.cast ∘ m + (y - z)) * e (t m)) :=
    .mul_left _ (.of_norm (by
      simpa only [norm_mul, norm_e_ofReal, mul_one, Complex.norm_real] using (summable_weight hτ (y - z)).norm))
  have fubini {β : Type} (φ : (n → ℤ) × (n → ℤ) ≃ β) {f : β → ℂ} (hf : Summable f) :
      ∑' b, f b = ∑' (d) (m), f (φ (d, m)) := (φ.tsum_eq f).symm.trans (φ.summable_iff.2 hf).tsum_prod
  have cauchy {f g : (n → ℤ) → ℂ} (hf : Summable (‖f ·‖)) (hg : Summable (‖g ·‖)) :
      (∑' m, f m) * ∑' m, g m = ∑' (d) (m), f m * g (m + d) :=
    (tsum_mul_tsum_of_summable_norm hf hg).trans <|
      fubini ⟨fun q => (q.2, q.2 + q.1), fun q => (q.2 - q.1, q.1), fun _ => by simp, fun _ => by simp⟩
        (summable_mul_of_summable_norm hf hg)
  refine (hw _).hasSum_iff.2 ?_
  simp only [realTheta_eq_tsum, Complex.conj_tsum, map_mul, conj_e, Complex.conj_ofReal, ← Complex.ofReal_neg]
  rw [cauchy (hs _ _) (hs _ _),
    fubini ⟨fun q => Sum.elim q.2 q.1, fun m => (m ∘ .inr, m ∘ .inl), fun _ => by simp, fun _ => by simp⟩ (hw _)]
  refine tsum_congr fun d => ?_
  obtain ⟨y₁, y₂, rfl⟩ : ∃ a b, Sum.elim a b = y := ⟨_, _, Sum.elim_comp_inl_inr y⟩
  obtain ⟨z₁, z₂, rfl⟩ : ∃ a b, Sum.elim a b = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
  simp only [Equiv.coe_fn_mk, Sum.elim_comp_inl, Sum.elim_comp_inr]
  set w : n → ℝ := Int.cast ∘ d + y₂ - z₂
  set a : n → ℝ := (2⁻¹ : ℝ) • w - y₂
  have H := (poisson_gaussian (hτ.2.smul (two_pos (α := ℝ))) a (y₁ - z₁ - τ.map re *ᵥ w)).mul_left
    (gaussian ((2⁻¹ : ℝ) • τ.map im) w * e ((y₂ ⬝ᵥ y₁ - z₂ ⬝ᵥ z₁ - w ⬝ᵥ (y₁ + z₁)) / 2 : ℝ))
  rw [← tsum_mul_left] at H
  have polar (r r' t t' : ℝ) : r * e t * (r' * e t') = (r * r' : ℝ) * e (t + t' : ℝ) := by
    push_cast; rw [e_add]; ring
  refine ((H.congr_fun fun k => ?_).tsum_eq).trans (tsum_congr fun m => ?_)
  · rw [polar, ← mul_assoc, ← Complex.ofReal_mul]
    refine congrArg₂ _ (congrArg _ ?_) (e_congr (k ⬝ᵥ d) ?_)
    · rw [show Int.cast ∘ Sum.elim k d + (Sum.elim y₁ y₂ - Sum.elim z₁ z₂) =
        Sum.elim (Int.cast ∘ k + (y₁ - z₁)) w by ext (i | i) <;> simp [w, add_sub_assoc]]
      rw [mul_left_comm, meanSquare, weight, lengthSq_elim hτ, gaussian, gaussian, ← Real.exp_add,
        inv_smul_of_posDef hτ.2 two_ne_zero]
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, add_sub_assoc]
      congr 2
      ring
    · simp only [splitForm, pairing, dotProduct]
      push_cast
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp [a, w]; ring
  · rw [polar, polar, show Int.cast ∘ m - y₂ = Int.cast ∘ m + a - (2⁻¹ : ℝ) • w by ext; simp [a]; ring,
      show Int.cast ∘ (m + d) - z₂ = Int.cast ∘ m + a + (2⁻¹ : ℝ) • w by ext; simp [a, w]; ring]
    generalize Int.cast ∘ m + a = s
    generalize w = v
    simp only [gaussian, ← Real.exp_add, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add,
      dotProduct_sub, dotProduct_smul, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_mulVec_comm (hτ.1.map re) v s]
    congr 3 <;> ring

def productCoeff (τ : Matrix n n ℂ) (a : n ⊕ n → ℝ) (m : n ⊕ n → ℤ) : ℂ :=
  meanSquare τ * weight τ (Int.cast ∘ m + a) *
    e ((splitForm (Int.cast ∘ m) + pairing (Int.cast ∘ m) a) / 2 : ℝ)

theorem norm_productCoeff (hτ : τ ∈ upperHalfSpace n) (a : n ⊕ n → ℝ) (m : n ⊕ n → ℤ) :
    ‖productCoeff τ a m‖ = meanSquare τ * weight τ (Int.cast ∘ m + a) := by
  rw [productCoeff, norm_mul, norm_e_ofReal]
  simp [abs_of_pos, meanSquare_pos hτ, weight_pos]

theorem hasSum_realTheta_add_mul_conj (hτ : τ ∈ upperHalfSpace n) (a y : n ⊕ n → ℝ) :
    HasSum (fun m => productCoeff τ a m * e (pairing (fun i => m i + a i / 2) y : ℝ))
      (realTheta τ (y + a) * conj (realTheta τ y)) := by
  refine (hasSum_realTheta_mul_conj hτ (y + a) y).congr_fun fun m => ?_
  rw [productCoeff, add_sub_cancel_left, mul_assoc, mul_assoc, ← e_add, ← Complex.ofReal_add]
  congr 4
  simp only [splitForm, pairing, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

theorem hasSum_theta_add_mul_conj (hτ : τ ∈ upperHalfSpace n) {a : n ⊕ n → ℚ}
    (ha : ∀ i, a i / 2 ∈ awayInt p) (y : n ⊕ n → ℚ_[p]) :
    HasSum (fun m => productCoeff τ (fun i => a i) m * stdChar p (pairing (fun i => m i + a i / 2) y))
      (theta τ (y + fun i => (a i : ℚ_[p])) * conj (theta τ y)) := by
  have hs := (summable_weight hτ fun i => a i).mul_left (meanSquare τ)
  refine (Summable.hasSum_iff (hs.of_norm_bounded fun m => by simp [norm_productCoeff hτ])).2 ?_
  revert y
  refine eq_of_eq_on_awayInt (continuous_tsum (fun m => by unfold pairing; fun_prop) hs
    fun m y => by simp [norm_productCoeff hτ]) (by fun_prop) fun r hr => ?_
  have h (i) : r i ∈ awayInt p := by simpa using add_mem (hr i) (hr i)
  have := theta_eq_realTheta (p := p) τ (y := fun i => r i + a i) fun i =>
    add_div (r i) (a i) 2 ▸ add_mem (hr i) (ha i)
  push_cast at this
  rw [Pi.add_def, this, theta_eq_realTheta τ hr]
  refine ((hasSum_realTheta_add_mul_conj hτ (fun i => a i) fun i => r i).congr_fun
    fun m => congrArg _ ?_).tsum_eq
  have hm (i j) := mul_mem (add_mem (intCast_mem _ (m i)) (ha i)) (h j)
  simpa [pairing] using stdChar_ratCast (p := p) (r := pairing (fun i => m i + a i / 2) r)
    (sum_mem fun i _ => sub_mem (hm _ _) (hm _ _))

def signedWeight (τ : Matrix n n ℂ) (m : n ⊕ n → ℤ) : ℝ := (-1) ^ splitForm m * weight τ (Int.cast ∘ m)

@[simp] theorem signedWeight_zero : signedWeight τ 0 = 1 := by
  simp [signedWeight, splitForm, weight, lengthSq]

@[simp] theorem abs_signedWeight (m : n ⊕ n → ℤ) : |signedWeight τ m| = weight τ (Int.cast ∘ m) := by
  simp [signedWeight, weight]

theorem signedWeight_ne_zero (τ : Matrix n n ℂ) (m : n ⊕ n → ℤ) : signedWeight τ m ≠ 0 :=
  abs_pos.1 (by rw [abs_signedWeight]; exact weight_pos _ _)

theorem lengthSq_eq_log (m : n ⊕ n → ℤ) :
    lengthSq τ (Int.cast ∘ m) = -2 / Real.pi * Real.log (signedWeight τ m) := by
  rw [← Real.log_abs, abs_signedWeight, weight, Real.log_exp]
  field_simp

theorem two_dvd_of_signedWeight {m m' : n ⊕ n → ℤ} (h : 0 < signedWeight τ' m' / signedWeight τ m) :
    2 ∣ splitForm m' - splitForm m := by
  rw [signedWeight, signedWeight, mul_div_mul_comm, ← zpow_sub₀ (by simp),
    mul_pos_iff_of_pos_right (div_pos (weight_pos _ _) (weight_pos _ _))] at h
  exact ((Int.even_or_odd _).resolve_right fun ho => by norm_num [ho.neg_one_zpow] at h).two_dvd

theorem productCoeff_zero (m : n ⊕ n → ℤ) : productCoeff τ 0 m = meanSquare τ * signedWeight τ m := by
  have : (-1 : ℂ) ^ splitForm m = e ((splitForm m : ℤ) / 2) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, e]
    ring_nf
  rw [signedWeight, mul_comm _ (weight _ _)]
  push_cast [this]
  simp [productCoeff, pairing, splitForm, mul_assoc]

theorem hasSum_norm_theta_sq (hτ : τ ∈ upperHalfSpace n) (κ : ℂ) (y : n ⊕ n → ℚ_[p]) :
    HasSum (fun m => (‖κ‖ ^ 2 * meanSquare τ * signedWeight τ m : ℝ) * stdChar p (pairing (Int.cast ∘ m) y))
      (‖κ * theta τ y‖ ^ 2 : ℝ) := by
  simpa [← Pi.zero_def, productCoeff_zero, Complex.mul_conj', mul_assoc, mul_pow, Function.comp_def] using
    (hasSum_theta_add_mul_conj hτ (a := 0) (by simp) y).mul_left (‖κ‖ ^ 2 : ℂ)

end MainClauses.AnabelianReciprocity.Forms.Siegel.Theta

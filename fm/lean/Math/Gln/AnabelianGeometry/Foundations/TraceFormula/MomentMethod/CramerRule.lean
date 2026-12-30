import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ExponentialSumTransport
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
variable {X ι η : Type} [Fintype ι]
theorem sum_norm_sq_sum_eq_sum_gram (Y : Finset X) (τ : ι → X → ℂ) (w : ι → ℂ) :
    ((∑ y ∈ Y, ‖∑ ρ, w ρ * τ ρ y‖ ^ 2 : ℝ) : ℂ) = ∑ ρ, ∑ ρ', w ρ * conj (w ρ') * ∑ y ∈ Y, τ ρ y * conj (τ ρ' y) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul_sum, Finset.mul_sum Y]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem abs_sum_norm_sq_div_sub_le_of_near_orthonormal (Y : Finset X) (τ : ι → X → ℂ) (w : ι → ℂ) (Q ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ ρ ρ', w ρ ≠ 0 → w ρ' ≠ 0 → ‖(∑ y ∈ Y, τ ρ y * conj (τ ρ' y)) / Q - if ρ = ρ' then 1 else 0‖ ≤ ε) :
    |(∑ y ∈ Y, ‖∑ ρ, w ρ * τ ρ y‖ ^ 2) / Q - ∑ ρ, ‖w ρ‖ ^ 2| ≤ ε * Fintype.card ι * ∑ ρ, ‖w ρ‖ ^ 2 := by
  have e : (((∑ y ∈ Y, ‖∑ ρ, w ρ * τ ρ y‖ ^ 2) / Q - ∑ ρ, ‖w ρ‖ ^ 2 : ℝ) : ℂ) =
      ∑ ρ, ∑ ρ', w ρ * conj (w ρ') * ((∑ y ∈ Y, τ ρ y * conj (τ ρ' y)) / Q - if ρ = ρ' then 1 else 0) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, sum_norm_sq_sum_eq_sum_gram]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← mul_div_assoc, ← Finset.sum_div]
    simp [Complex.mul_conj']
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
  calc _ ≤ ∑ ρ, ∑ ρ', ‖w ρ‖ * ‖w ρ'‖ * ε := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ' _ => ?_))
        by_cases a : w ρ = 0; · simp [a]
        by_cases b : w ρ' = 0; · simp [b]
        rw [norm_mul, norm_mul, Complex.norm_conj]; gcongr; exact h ρ ρ' a b
    _ = ε * (∑ ρ, ‖w ρ‖) ^ 2 := by simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact sq_sum_le_card_mul_sum_sq
theorem coeff_eq_zero_of_near_orthonormal_of_vanish_off (Y E : Finset X) (τ : ι → X → ℂ) (w : ι → ℂ) (Q ε b : ℝ) (hQ : 0 < Q) (hε : 0 ≤ ε) (hb : ∀ ρ, ∀ y ∈ Y, y ∈ E → ‖τ ρ y‖ ≤ b)
    (h : ∀ ρ ρ', w ρ ≠ 0 → w ρ' ≠ 0 → ‖(∑ y ∈ Y, τ ρ y * conj (τ ρ' y)) / Q - if ρ = ρ' then 1 else 0‖ ≤ ε)
    (h1 : (ε + E.card * b ^ 2 / Q) * Fintype.card ι < 1) (h0 : ∀ y ∈ Y, y ∉ E → ∑ ρ, w ρ * τ ρ y = 0) (ρ : ι) : w ρ = 0 := by
  have := abs_sum_norm_sq_div_sub_le_of_near_orthonormal (Y \ E) τ w Q (ε + E.card * b ^ 2 / Q) (by positivity) (fun ρ ρ' a a' => by
    have e := Finset.sum_inter_add_sum_sdiff Y E fun y => τ ρ y * conj (τ ρ' y)
    rw [← eq_sub_iff_add_eq'] at e
    rw [e, sub_div, sub_right_comm]
    refine (norm_sub_le _ _).trans (add_le_add (h ρ ρ' a a') ?_)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hQ.le]
    gcongr
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (b ^ 2) fun y hy => ?_).trans ?_)
    · rw [Finset.mem_inter] at hy
      rw [norm_mul, Complex.norm_conj, sq]
      exact mul_le_mul (hb _ _ hy.1 hy.2) (hb _ _ hy.1 hy.2) (norm_nonneg _) ((norm_nonneg _).trans (hb ρ _ hy.1 hy.2))
    · rw [nsmul_eq_mul]; gcongr; exact Finset.inter_subset_right)
  rw [Finset.sum_eq_zero (fun y hy => by rw [Finset.mem_sdiff] at hy; simp [h0 y hy.1 hy.2])] at this
  have p : 0 ≤ ∑ ρ, ‖w ρ‖ ^ 2 := by positivity
  rw [zero_div, zero_sub, abs_neg, abs_of_nonneg p] at this
  have z : ∑ ρ, ‖w ρ‖ ^ 2 = 0 := by nlinarith
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 z ρ (Finset.mem_univ _)
theorem tendsto_one_of_abs_sub_le_mul (G m δ : ℕ → ℝ) (hG : Tendsto G atTop (𝓝 1)) (hδ : Tendsto δ atTop (𝓝 0)) (hm : ∀ n, 0 ≤ m n)
    (h : ∀ᶠ n in atTop, |G n - m n| ≤ δ n * m n) : Tendsto m atTop (𝓝 1) := by
  have : Tendsto (fun n => G n - m n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => |δ n| * 4) ?_ (by simpa using hδ.abs.mul_const 4)
    filter_upwards [h, hG.eventually_lt_const one_lt_two, hδ.eventually_lt_const one_half_pos] with n a b c
    have := hm n
    have d : m n ≤ 4 := by nlinarith [(abs_le.1 a).1]
    exact a.trans (mul_le_mul (le_abs_self _) d this (abs_nonneg _))
  simpa using hG.sub this
theorem exists_denominator_by_cramer (Y : Finset X) (τ : ℕ → ι → X → ℂ) (act : ι → Prop) (μ : ℕ → η → ι → ℂ) (h0 : ∀ m i ρ, ¬ act ρ → μ m i ρ = 0)
    (hτ : ∀ ρ, ∀ y ∈ Y, (fun m => τ m ρ y) ∈ unitModulusGeometricSums) (ha : ∀ i, ∀ y ∈ Y, (fun m => ∑ ρ, μ m i ρ * τ m ρ y) ∈ unitModulusGeometricSums)
    (hi : ∀ w : ι → ℂ, (∀ y ∈ Y, ∑ ρ, w ρ * τ 0 ρ y = 0) → ∀ ρ, act ρ → w ρ = 0) :
    ∃ De ∈ unitModulusGeometricSums, De 0 ≠ 0 ∧ ∀ i ρ, (fun m => De m * μ m i ρ) ∈ unitModulusGeometricSums := by
  let M : Matrix ι ι (ℕ → ℂ) := fun ρ ρ' => (∑ y ∈ Y, conj (τ 0 ρ' y) • fun m => τ m ρ y) + if ρ = ρ' ∧ ¬ act ρ then 1 else 0
  have hM : ∀ ρ ρ', M ρ ρ' ∈ unitModulusGeometricSums := fun ρ ρ' =>
    add_mem (sum_mem fun y hy => unitModulusGeometricSums.smul_mem (hτ ρ y hy) _) (by split_ifs; exacts [one_mem _, zero_mem _])
  let M' : Matrix ι ι unitModulusGeometricSums := fun ρ ρ' => ⟨M ρ ρ', hM ρ ρ'⟩
  have e : unitModulusGeometricSums.val.toRingHom.mapMatrix M' = M := rfl
  have hv : ∀ (v : ι → ℂ) m ρ', ∑ ρ, v ρ * M ρ ρ' m = (∑ y ∈ Y, conj (τ 0 ρ' y) * ∑ ρ, v ρ * τ m ρ y) + if act ρ' then 0 else v ρ' := by
    intro v m ρ'
    simp only [M, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_eq_single ρ' (fun ρ _ h => by simp [h]) (by simp)]
      by_cases h : act ρ' <;> simp [h]
  refine ⟨M.det, by rw [← e, ← RingHom.map_det]; exact M'.det.2, fun h => ?_, fun i ρ => ?_⟩
  · have : ((Pi.evalRingHom (fun _ : ℕ => ℂ) 0).mapMatrix M).det = 0 := by rw [← RingHom.map_det]; exact h
    obtain ⟨v, v0, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 this
    have h2 : ∀ ρ', (∑ y ∈ Y, conj (τ 0 ρ' y) * ∑ ρ, v ρ * τ 0 ρ y) + (if act ρ' then 0 else v ρ') = 0 := fun ρ' => by
      rw [← hv]; exact congrFun h1 ρ'
    have h3 : (((∑ y ∈ Y, ‖∑ ρ, v ρ * τ 0 ρ y‖ ^ 2) + ∑ ρ, (if act ρ then 0 else ‖v ρ‖ ^ 2) : ℝ) : ℂ) = 0 := by
      rw [← Finset.sum_eq_zero (s := Finset.univ) fun ρ' _ => (congrArg (conj (v ρ') * ·) (h2 ρ')).trans (mul_zero _)]
      simp only [mul_add, Finset.sum_add_distrib, Complex.ofReal_add]
      congr 1
      · simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum Y]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
        split_ifs <;> simp [Complex.conj_mul']
    rw [Complex.ofReal_eq_zero, add_eq_zero_iff_of_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h3
    apply v0; ext ρ
    by_cases a : act ρ
    · exact hi v (fun y hy => by simpa using h3.1 y hy) ρ a
    · simpa [a] using h3.2 ρ (Finset.mem_univ _)
  · have h1 : ∀ ρ', Matrix.vecMul (fun ρ m => μ m i ρ) M ρ' ∈ unitModulusGeometricSums := fun ρ' => by
      convert unitModulusGeometricSums.sum_mem (t := Y) fun y hy => unitModulusGeometricSums.smul_mem (ha i y hy) (conj (τ 0 ρ' y)) using 1
      ext m
      have := hv (μ m i) m ρ'
      rw [show (if act ρ' then 0 else μ m i ρ') = 0 by split_ifs with a; exacts [rfl, h0 _ _ _ a], add_zero] at this
      simpa [Matrix.vecMul, dotProduct] using this
    have h2 : ∀ ρ', M.adjugate ρ' ρ ∈ unitModulusGeometricSums := fun ρ' => by rw [← e, ← RingHom.map_adjugate]; exact (M'.adjugate ρ' ρ).2
    have h3 : Matrix.vecMul (Matrix.vecMul (fun ρ m => μ m i ρ) M) M.adjugate ρ ∈ unitModulusGeometricSums := sum_mem fun ρ' _ => mul_mem (h1 ρ') (h2 ρ')
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at h3
    exact h3
end PadicSections.G.FunctionFieldLanglands

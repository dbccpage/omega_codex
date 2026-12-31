import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Basic

open NumberField Filter Complex CongruenceSubgroup MeasureTheory Topology Asymptotics
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Rapid IsSmooth along)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Axis
variable {κ : ArchimedeanType} {c : ℤ → ℂ} {f : ℍ → ℂ} {e : ℕ} {δ : ℂ}

lemma exists_norm_axisTerm_le_geometric (hW : St_bessel κ) (hc : Expands κ f c) (he : e ≤ 1) : ∃ K ≥ 0, ∀ y > (0 : ℝ), ∀ n : ℕ,
    ‖c n * (n * y : ℂ) ^ e * κ.W (n * y)‖ ≤ K * Real.exp (-y / 2) ^ n := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := hW
  obtain ⟨h0, ⟨B, hB⟩, -⟩ := hc
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B * 2 * |C|, by positivity, fun y hy n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [h0]; positivity
  have t : 0 < n * y := by positivity
  have h1 : ‖(n * y : ℂ) ^ e‖ ≤ 2 * Real.exp (n * y / 2) := by
    have := Real.add_one_le_exp (n * y / 2)
    have q : ‖(n * y : ℂ)‖ = n * y := by simp [abs_of_pos hy]
    interval_cases e
    · simp only [pow_zero, norm_one]; linarith
    · rw [pow_one, q]; linarith
  have h2 : ‖(κ.W (n * y) : ℂ)‖ ≤ |C| * Real.exp (-(n * y)) := by
    rw [norm_real, Real.norm_eq_abs]; exact (hC _ t).trans (by gcongr; exact le_abs_self C)
  rw [norm_mul, norm_mul, ← Real.exp_nat_mul, show n * (-y / 2) = n * y / 2 + -(n * y) by ring, Real.exp_add]
  calc _ ≤ B * (2 * Real.exp (n * y / 2)) * (|C| * Real.exp (-(n * y))) := by gcongr; exact hB _
    _ = _ := by ring

lemma geo {y : ℝ} (hy : 0 < y) (K : ℝ) : Summable fun n : ℕ => K * Real.exp (-y / 2) ^ n :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left K

lemma summable_norm_axisTerm (hW : St_bessel κ) (hc : Expands κ f c) (he : e ≤ 1) {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ => ‖c n * (n * y : ℂ) ^ e * κ.W (n * y)‖ := by
  obtain ⟨K, -, h⟩ := exists_norm_axisTerm_le_geometric hW hc he
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (h y hy) (geo hy K)

lemma hasSum_axisTerm (hW : St_bessel κ) (hc : Expands κ f c) (he : e ≤ 1) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => c n * (n * y : ℂ) ^ e * κ.W (n * y)) (axis κ e c y) := (summable_norm_axisTerm hW hc he hy).of_norm.hasSum

lemma cont (hW : St_bessel κ) (hc : Expands κ f c) (he : e ≤ 1) : ContinuousOn (axis κ e c) (.Ioi 0) := fun y (hy : 0 < y) => by
  obtain ⟨K, K0, h⟩ := exists_norm_axisTerm_le_geometric hW hc he
  have p : ∀ x ∈ Set.Ioi (y / 2), 0 < x := fun x hx => (half_pos hy).trans hx
  have : ContinuousOn (axis κ e c) (.Ioi (y / 2)) := by
    refine continuousOn_tsum (fun n => ?_) (geo (half_pos hy) K) fun n x hx => (h x (p x hx) n).trans (by gcongr; exact le_of_lt hx)
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [Nat.cast_zero, hc.1, zero_mul]; exact continuousOn_const
    refine .mul (by fun_prop) (continuous_ofReal.comp_continuousOn (hW.1.comp (by fun_prop) fun x hx => ?_))
    exact mul_pos (by positivity) (p x hx)
  exact (this.continuousAt (Ioi_mem_nhds (half_lt_self hy))).continuousWithinAt

lemma bound (hW : St_bessel κ) (hc : Expands κ f c) (he : e ≤ 1) (m : ℕ) : ∃ A, ∀ y > (0 : ℝ), ‖axis κ e c y‖ ≤ A * (y ^ (m + 1))⁻¹ := by
  obtain ⟨K, K0, h⟩ := exists_norm_axisTerm_le_geometric hW hc he
  refine ⟨K * (m + 1).factorial * 2 ^ (m + 1), fun y hy => ?_⟩
  have r0 := Real.exp_pos (-y / 2)
  have r1 : Real.exp (-y / 2) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have s := (hasSum_nat_add_iff' 1).2 (hasSum_axisTerm hW hc he hy)
  rw [Finset.sum_range_one, Nat.cast_zero, hc.1, zero_mul, zero_mul, sub_zero] at s
  have := s.norm_le_of_bounded ((hasSum_geometric_of_lt_one r0.le r1).mul_left (K * Real.exp (-y / 2))) fun n => (h y hy (n + 1)).trans_eq (by ring)
  refine this.trans ?_
  have u : 1 + (y / 2) ^ (m + 1) / (m + 1).factorial ≤ Real.exp (y / 2) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (half_pos hy).le (m + 2))
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have : 0 ≤ ∑ k ∈ Finset.range m, (y / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith
  have v : Real.exp (-y / 2) * (1 - Real.exp (-y / 2))⁻¹ = (Real.exp (y / 2) - 1)⁻¹ := by
    rw [neg_div, Real.exp_neg, ← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ (Real.exp_pos _).ne']
  rw [mul_assoc, v]
  calc _ ≤ K * ((y / 2) ^ (m + 1) / (m + 1).factorial)⁻¹ := by gcongr; linarith
    _ = _ := by rw [div_pow]; field_simp

lemma top (hW : St_bessel κ) (hc : Expands κ f c) (he : e ≤ 1) (m : ℕ) : axis κ e c =O[atTop] fun y => (y ^ m)⁻¹ := by
  obtain ⟨A, h⟩ := bound hW hc he m
  refine .of_bound |A| ((eventually_ge_atTop 1).mono fun y hy => (h y (by linarith)).trans ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  · exact le_abs_self A
  · simp

lemma line (hc : Expands κ f c) (hp : ∀ n : ℕ, c (-n) = δ * c n) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasSum (fun n : ℕ => c n * κ.W (n * y) * (exp (2 * π * I * n * x) + δ * exp (-(2 * π * I * n * x)))) ((√y : ℂ) ^ κ.k * f (ofComplex (x + y * I))) := by
  have i : 0 < (x + y * I).im := by simpa using hy
  have := (hc.2.2 (ofComplex (x + y * I))).nat_add_neg
  rw [ofComplex_apply_of_im_pos i] at this ⊢
  simp only [hc.1, zero_mul, add_zero, hp] at this
  convert this using 2 with n
  · simp; ring
  · simp

lemma value (hW : St_bessel κ) (hc : Expands κ f c) (hp : ∀ n : ℕ, c (-n) = δ * c n) {y : ℝ} (hy : 0 < y) :
    (√y : ℂ) ^ κ.k * f (ofComplex (y * I)) = (1 + δ) * axis κ 0 c y := by
  have := line hc hp hy 0
  have t := (hasSum_axisTerm hW hc zero_le_one hy).mul_left (1 + δ)
  simp only [ofReal_zero, zero_add, mul_zero, neg_zero, exp_zero, mul_one, pow_zero] at this t
  exact this.unique (by simpa only [mul_comm] using t)

lemma slope (hW : St_bessel κ) (hc : Expands κ f c) (hp : ∀ n : ℕ, c (-n) = δ * c n) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ => (√y : ℂ) ^ κ.k * f (ofComplex (x + y * I))) (2 * π * I / y * (1 - δ) * axis κ 1 c y) 0 := by
  have y0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have d (n : ℕ) (x : ℝ) : HasDerivAt (fun x : ℝ => 2 * π * I * n * x) (2 * π * I * n) x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).const_mul (2 * π * I * n)
  have := hasDerivAt_tsum (u := fun n : ℕ => ‖c n * (n * y : ℂ) ^ 1 * κ.W (n * y)‖ * (‖2 * π * I / y‖ * (1 + ‖δ‖))) (y₀ := 0)
    (g := fun (n : ℕ) (x : ℝ) => c n * κ.W (n * y) * (exp (2 * π * I * n * x) + δ * exp (-(2 * π * I * n * x))))
    (g' := fun (n : ℕ) (x : ℝ) => c n * (n * y : ℂ) ^ 1 * κ.W (n * y) * (2 * π * I / y * (exp (2 * π * I * n * x) - δ * exp (-(2 * π * I * n * x)))))
    ((summable_norm_axisTerm hW hc le_rfl hy).mul_right _) (fun n x => ?_) (fun n x => ?_) (line hc hp hy 0).summable 0
  · convert this using 1
    · funext x; exact (line hc hp hy x).tsum_eq.symm
    · simp only [ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one]
      rw [tsum_mul_right, mul_comm]; rfl
  · convert (((d n x).cexp).add (((d n x).neg.cexp).const_mul δ)).const_mul (c n * κ.W (n * y)) using 1
    simp only [Pi.neg_apply]; field_simp; ring
  · rw [norm_mul, norm_mul _ (_ - _)]
    gcongr
    refine (norm_sub_le _ _).trans_eq ?_
    simp [norm_exp]

lemma lsum (hc : Expands κ f c) {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (fun n : ℕ => √(n : ℝ) * c n) s := by
  obtain ⟨-, ⟨B, hB⟩, -⟩ := hc
  refine LSeriesSummable_of_le_const_mul_rpow (x := 3 / 2) (by linarith) ⟨B, fun n _ => ?_⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, mul_comm, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
  gcongr; exact hB _

lemma mellin_axis_eq_LSeries (hW : St_bessel κ) (hc : Expands κ f c) (he : e ≤ 1) (hk : e = 1 → κ.k = 0) {s : ℂ} (hs : 2 < s.re) :
    2 * mellin (axis κ e c) (s - 1 / 2) = LSeries (fun n : ℕ => √(n : ℝ) * c n) s * ((κ.shifts e 1).map fun m => Gammaℝ (s + m)).prod := by
  obtain ⟨a, b⟩ := hW.2.2.2.2 e he hk s (by linarith)
  rw [← b, ← Maass.Automorphic.Series.mellin_series (J := fun y => (2 : ℂ) • axis κ e c y) a (lsum hc hs) fun y hy => ?_, mellin_const_smul, smul_eq_mul]
  convert (hasSum_axisTerm hW hc he hy).mul_left 2 using 2 with n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hc.1]
  · have := sqrt_ne hn
    push_cast; field_simp

lemma shifts_re (κ : ArchimedeanType) (e : ℕ) : ∀ m ∈ κ.shifts e 1, 0 ≤ m.re := by
  cases κ <;> simp [ArchimedeanType.shifts, Multiset.range_succ] <;> first | positivity | (constructor <;> positivity)

end GeneralLinearForms.ClassicalNewforms.Axis

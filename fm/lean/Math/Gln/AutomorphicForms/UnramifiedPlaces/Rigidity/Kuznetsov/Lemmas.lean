import Mathlib

open Filter Topology Matrix
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.KuznetsovSpectralSide

theorem open_re (y : ℝ) : IsOpen {s : ℂ | y < s.re} := isOpen_lt continuous_const Complex.continuous_re
theorem open_strip (x y : ℝ) : IsOpen {s : ℂ | x < s.re ∧ s.re < y} := (open_re x).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem ident {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 1 < s.re}) (hG : DifferentiableOn ℂ G {s | 1 < s.re}) {x : ℝ}
    (h : ∀ s : ℂ, x < s.re → F s = G s) : Set.EqOn F G {s | 1 < s.re} := by
  refine (hF.analyticOnNhd (open_re 1)).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd (open_re 1))
    (convex_halfSpace_re_gt 1).isPreconnected (z₀ := (max x 1 + 1 : ℝ)) ?_ (eventually_of_mem ((open_re x).mem_nhds ?_) h)
  · show 1 < max x 1 + 1
    linarith [le_max_right x 1]
  · show x < max x 1 + 1
    linarith [le_max_left x 1]

theorem strips {F : ℂ → ℂ} (h : ∀ x > (1 : ℝ), ∀ y : ℝ, DifferentiableOn ℂ F {s | x < s.re ∧ s.re < y}) : DifferentiableOn ℂ F {s | 1 < s.re} := fun s hs => by
  have hs : 1 < s.re := hs
  exact ((h ((1 + s.re) / 2) (by linarith) (s.re + 1)).differentiableAt ((open_strip _ _).mem_nhds ⟨by linarith, by linarith⟩)).differentiableWithinAt

theorem diff_tsum {ι : Type} {a : ι → ℝ} (a0 : ∀ i, 0 ≤ a i) {B : ℝ} (ha : ∀ F : Finset ι, ∑ i ∈ F, a i ≤ B) {f : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ i, DifferentiableOn ℂ (f i) U) {M : ℝ} (h : ∀ s ∈ U, ∀ F : Finset ι, ∑ i ∈ F, ‖f i s‖ ≤ M * √(∑ i ∈ F, a i)) :
    DifferentiableOn ℂ (fun s => ∑' i, f i s) U := by
  have M0 : 0 < |M| + 1 := by positivity
  have h' s (hs : s ∈ U) (F : Finset ι) (c : ℝ) (e : ∑ i ∈ F, a i ≤ c) : ∑ i ∈ F, ‖f i s‖ ≤ (|M| + 1) * √c :=
    (h s hs F).trans (mul_le_mul (by linarith [le_abs_self M]) (Real.sqrt_le_sqrt e) (Real.sqrt_nonneg _) M0.le)
  have t : TendstoUniformlyOn (fun (F : Finset ι) s => ∑ i ∈ F, f i s) (fun s => ∑' i, f i s) atTop U := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨F₀, h₀⟩ := summable_iff_vanishing_norm.1 (summable_of_sum_le a0 ha) ((ε / 2 / (|M| + 1)) ^ 2) (by positivity)
    filter_upwards [eventually_ge_atTop F₀] with F hF s hs
    have sm : Summable fun i => f i s := .of_norm (summable_of_sum_le (fun _ => norm_nonneg _) fun G => h' s hs G B (ha G))
    refine (le_of_tendsto (Tendsto.dist sm.hasSum tendsto_const_nhds) ?_).trans_lt (half_lt_self hε)
    filter_upwards [eventually_ge_atTop F] with G hG
    rw [dist_eq_norm, ← Finset.sum_sdiff_eq_sub hG]
    refine (norm_sum_le _ _).trans ((h' s hs _ _ ((le_abs_self _).trans (h₀ _ (Finset.sdiff_disjoint.mono_right hF)).le)).trans (le_of_eq ?_))
    rw [Real.sqrt_sq (by positivity)]; field_simp
  exact t.tendstoLocallyUniformlyOn.differentiableOn (.of_forall fun F => DifferentiableOn.fun_sum fun i _ => hf i) hU

theorem geo_sum {ι : Type} {u : ℕ → ι → ℂ} {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1) {R : Finset ι → ℝ} (h : ∀ j F, ∑ i ∈ F, ‖u j i‖ ≤ θ ^ j * R F) (F : Finset ι) :
    ∑ i ∈ F, ‖∑' j, u j i‖ ≤ (1 - θ)⁻¹ * R F := by
  have g (c : ℝ) := (hasSum_geometric_of_lt_one θ0 θ1).mul_right c
  have sm i : Summable fun j => ‖u j i‖ := .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by simpa using h j {i}) (g (R {i})).summable
  refine (Finset.sum_le_sum fun i _ => norm_tsum_le_tsum_norm (sm i)).trans ?_
  exact hasSum_le (fun j => h j F) (hasSum_sum fun i _ => (sm i).hasSum) (g _)

theorem ev_exp (C : ℝ) : ∀ᶠ j : ℕ in atTop, C ≤ Real.exp j :=
  (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
theorem ev_nat (C : ℝ) : ∀ᶠ j : ℕ in atTop, C ≤ j := tendsto_natCast_atTop_atTop.eventually_ge_atTop C

theorem norm_sq_sum_smul_of_orthogonal {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x : ι → E} (o : ∀ i j, i ≠ j → inner ℂ (x i) (x j) = 0) {a : ι → ℂ} (ha : ∀ i, ‖a i‖ = 1)
    (F : Finset ι) : ‖∑ i ∈ F, a i • x i‖ ^ 2 = ∑ i ∈ F, ‖x i‖ ^ 2 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F h ih =>
    have z : inner ℂ (a i • x i) (∑ j ∈ F, a j • x j) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj => by rw [inner_smul_left, inner_smul_right, o i j fun e => h (e ▸ hj), mul_zero, mul_zero]
    rw [Finset.sum_insert h, Finset.sum_insert h, norm_add_sq (𝕜 := ℂ), z, ih, norm_smul, ha, one_mul]
    simp
theorem sq_step {X V Q P C N : ℝ} (h : X ^ 2 * V ≤ C * N) (N0 : 0 ≤ N) (hV : 1 ≤ V * (Q * P)) (Q1 : 1 ≤ Q) (P0 : 0 ≤ P) : X ≤ √(|C| * P) * Q * √N := by
  have Q0 : 0 ≤ Q := zero_le_one.trans Q1
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, mul_pow, Real.sq_sqrt N0, Real.sq_sqrt (by positivity)]
  calc X ^ 2 ≤ X ^ 2 * (V * (Q * P)) := le_mul_of_one_le_right (sq_nonneg _) hV
    _ = X ^ 2 * V * (Q * P) := by ring
    _ ≤ |C| * N * (Q ^ 2 * P) := mul_le_mul (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) N0))
      (mul_le_mul_of_nonneg_right (by nlinarith) P0) (by positivity) (by positivity)
    _ = _ := by ring
theorem pw {Q : ℝ} (hQ : 1 ≤ Q) {s : ℂ} (hs : 1 ≤ s.re) (j : ℕ) : ‖((Q : ℂ) ^ (-s)) ^ j‖ * Q ^ (3 * j / 4 : ℝ) ≤ (Q ^ (-(1 / 4) : ℝ)) ^ j := by
  have Q0 : 0 < Q := zero_lt_one.trans_le hQ
  rw [norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos Q0, ← Real.rpow_mul_natCast Q0.le, ← Real.rpow_mul_natCast Q0.le, ← Real.rpow_add Q0, Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith [j.cast_nonneg (α := ℝ)])
theorem sqrt_sum {ι : Type} {a b : ι → ℝ} {c : ℝ} (c0 : 0 ≤ c) (a0 : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ c * b i) (F : Finset ι) :
    √(∑ i ∈ F, a i ^ 2) ≤ c * √(∑ i ∈ F, b i ^ 2) :=
  calc _ ≤ √(c ^ 2 * ∑ i ∈ F, b i ^ 2) := Real.sqrt_le_sqrt (by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (a0 i) (h i) 2)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq c0]
theorem exp_level {Q : ℝ} (Q0 : 0 < Q) (C : ℝ) (n m : ℕ) : Real.exp ((C + n * Real.log Q) * m) = Real.exp (C * m) * Q ^ (n * m) := by
  rw [show (C + n * Real.log Q) * m = C * m + (n * m : ℕ) * Real.log Q by push_cast; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log Q0]
theorem exp_strip {s : ℂ} {y : ℝ} (hs : |s.re| ≤ y) (r : ℕ) (t : ℝ) : ‖Complex.exp ((s - 1 + r / 2) * t)‖ ≤ Real.exp ((y + 1 + r) * |t|) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
  have : (s - 1 + r / 2).re = s.re - 1 + r / 2 := by simp
  have r0 : (0 : ℝ) ≤ r := r.cast_nonneg
  rw [this, abs_le] at *
  constructor <;> linarith [hs.1, hs.2]

section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {l m n : ℕ}
def EntriesNormLe₁₃ (A : Matrix (Fin m) (Fin n) K) (c : ℝ) : Prop := ∀ i j, ‖A i j‖ ≤ c
theorem EntriesNormLe₁₃.mul {A : Matrix (Fin l) (Fin m) K} {B : Matrix (Fin m) (Fin n) K} {a b : ℝ} (hA : EntriesNormLe₁₃ A a) (hB : EntriesNormLe₁₃ B b) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    EntriesNormLe₁₃ (A * B) (a * b) := fun i j => by
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg a0 b0) fun k _ => by
    rw [norm_mul]; exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) a0
omit [IsUltrametricDist K] in
theorem le_one {c : ℝ} (h : 1 ≤ c) : EntriesNormLe₁₃ (1 : Matrix (Fin n) (Fin n) K) c := fun i j => by
  rw [one_apply]; split_ifs
  · simpa using h
  · simpa using zero_le_one.trans h
theorem EntriesNormLe₁₃.add {A B : Matrix (Fin m) (Fin n) K} {c : ℝ} (hA : EntriesNormLe₁₃ A c) (hB : EntriesNormLe₁₃ B c) : EntriesNormLe₁₃ (A + B) c := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))
omit [IsUltrametricDist K] in
theorem EntriesNormLe₁₃.neg {A : Matrix (Fin m) (Fin n) K} {c : ℝ} (hA : EntriesNormLe₁₃ A c) : EntriesNormLe₁₃ (-A) c := fun i j => by simpa using hA i j
theorem EntriesNormLe₁₃.sub {A B : Matrix (Fin m) (Fin n) K} {c : ℝ} (hA : EntriesNormLe₁₃ A c) (hB : EntriesNormLe₁₃ B c) : EntriesNormLe₁₃ (A - B) c := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg
omit [IsUltrametricDist K] in
theorem EntriesNormLe₁₃.mono {A : Matrix (Fin m) (Fin n) K} {c d : ℝ} (hA : EntriesNormLe₁₃ A c) (h : c ≤ d) : EntriesNormLe₁₃ A d := fun i j => (hA i j).trans h
theorem EntriesNormLe₁₃.det {A : Matrix (Fin n) (Fin n) K} (hA : EntriesNormLe₁₃ A 1) : ‖A.det‖ ≤ 1 := by
  rw [det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_mul, norm_prod]
  exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one K _) (by positivity) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hA _ _)
theorem EntriesNormLe₁₃.inv {y : GL (Fin n) K} (hy : EntriesNormLe₁₃ y.val 1) : EntriesNormLe₁₃ y⁻¹.val ‖y.val.det‖⁻¹ := fun i j => by
  rw [coe_units_inv, inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, adjugate_apply]
  refine mul_le_of_le_one_right (by positivity) (EntriesNormLe₁₃.det fun a b => ?_)
  rw [updateRow_apply]; split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hy a b
theorem conj_le {x k : GL (Fin n) K} {c e : ℝ} (c0 : 0 ≤ c) (e0 : 0 ≤ e) (hi : EntriesNormLe₁₃ x⁻¹.val 1) (hx : EntriesNormLe₁₃ x.val e) (hk : EntriesNormLe₁₃ (k.val - 1) c) :
    EntriesNormLe₁₃ ((x⁻¹ * k * x).val - 1) (c * e) := by
  have : (x⁻¹ * k * x).val - 1 = x⁻¹.val * (k.val - 1) * x.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul]; rfl
  rw [this]; simpa using (hi.mul hk zero_le_one c0).mul hx (by simpa using c0) e0
theorem inv_le {k : GL (Fin n) K} {c : ℝ} (c0 : 0 ≤ c) (hi : EntriesNormLe₁₃ k⁻¹.val 1) (hk : EntriesNormLe₁₃ (k.val - 1) c) : EntriesNormLe₁₃ (k⁻¹.val - 1) c := by
  have : k⁻¹.val - 1 = -(k⁻¹.val * (k.val - 1)) := by rw [Matrix.mul_sub, Matrix.mul_one, Units.inv_mul, neg_sub]
  rw [this]; simpa using (hi.mul hk zero_le_one c0).neg
theorem le_of_sub {A : Matrix (Fin n) (Fin n) K} {c : ℝ} (h : 1 ≤ c) (hA : EntriesNormLe₁₃ (A - 1) c) : EntriesNormLe₁₃ A c := by
  simpa using hA.add (le_one h)
end

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.KuznetsovSpectralSide

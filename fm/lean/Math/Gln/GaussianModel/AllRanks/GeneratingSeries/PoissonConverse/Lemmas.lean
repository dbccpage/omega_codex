import Mathlib

noncomputable section

namespace Grand.Series.Converse

open MeasureTheory Filter Topology Finset
open scoped SchwartzMap ContDiff FourierTransform

section Schwartz

variable {V E : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]

def Falls (f : V → E) : Prop := ∀ k : ℕ, ∃ M, ∀ x, (1 + ‖x‖) ^ k * ‖f x‖ ≤ M

theorem Falls.pow_le {f : V → E} (h : Falls f) (k : ℕ) : ∃ M, ∀ x, ‖x‖ ^ k * ‖f x‖ ≤ M :=
  (h k).imp fun _ l x => le_trans (by gcongr; simp) (l x)

theorem Falls.fderiv [NormedSpace ℝ V] [NormedSpace ℝ E] {f : V → E} (h : Falls f) (d : Differentiable ℝ f) {A : NNReal}
    (l : LipschitzWith A (fderiv ℝ f)) : Falls (_root_.fderiv ℝ f) := fun k => by
  obtain ⟨M, m⟩ := h (k + k)
  have m0 : 0 ≤ M := le_trans (by positivity) (m 0)
  refine ⟨2 * (2 ^ (k + k) * M) + A, fun x => ?_⟩
  set r := ((1 + ‖x‖) ^ k)⁻¹ with hr
  have p : 0 < r := by positivity
  have o : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
  have near (y) (c : ‖y - x‖ ≤ r) : ‖f y‖ ≤ r * r * (2 ^ (k + k) * M) := by
    rw [hr, ← mul_inv, ← pow_add, le_inv_mul_iff₀ (by positivity)]
    calc _ ≤ (2 * (1 + ‖y‖)) ^ (k + k) * ‖f y‖ := by gcongr; linarith [norm_le_insert y x, norm_nonneg y]
      _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr; exact m y
  rw [← le_inv_mul_iff₀ (by positivity), ← hr]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v u => le_of_mul_le_mul_left ?_ p
  have n : ‖x + r • v - x‖ = r := by simp [norm_smul, u, p.le]
  have t := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le' (f := f) (φ := _root_.fderiv ℝ f x) (C := A * r) (fun y _ => d y)
    (fun y c => (l.norm_sub_le y x).trans (by gcongr; exact mem_closedBall_iff_norm.1 c)) (Metric.mem_closedBall_self p.le)
    (mem_closedBall_iff_norm.2 n.le)
  have e : ‖_root_.fderiv ℝ f x (x + r • v - x)‖ = r * ‖_root_.fderiv ℝ f x v‖ := by simp [norm_smul, abs_of_pos p]
  rw [n] at t
  linarith [near _ n.le, near x (by simp [p.le]), norm_sub_le (f (x + r • v)) (f x),
    norm_le_insert (f (x + r • v) - f x) (_root_.fderiv ℝ f x (x + r • v - x))]

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem Falls.integrable {f : V → E} (h : Falls f) (c : Continuous f) (k : ℕ) : Integrable fun x => ‖x‖ ^ k * ‖f x‖ :=
  integrable_of_le_of_pow_mul_le (by simpa using (h 0).choose_spec) (h.pow_le _).choose_spec c.aestronglyMeasurable

theorem exists_schwartz [NormedSpace ℂ E] [CompleteSpace E] {g : V → E} (c : Continuous g) (h : Falls g) (h' : Falls (𝓕⁻ g)) :
    ∃ F : 𝓢(V, E), ⇑F = 𝓕⁻ g ∧ ⇑(𝓕 F : 𝓢(V, E)) = g := by
  have n : Falls fun x => g (-x) := fun k => (h k).imp fun M l x => by simpa using l (-x)
  have i := n.integrable (c.comp continuous_neg)
  have s : ContDiff ℝ ∞ (𝓕⁻ g) := by rw [Real.fourierInv_eq_fourier_comp_neg]; exact Real.contDiff_fourier fun k _ => i k
  have b (j : ℕ) : ∃ A, ∀ x, ‖iteratedFDeriv ℝ j (𝓕⁻ g) x‖ ≤ A := by
    rw [Real.fourierInv_eq_fourier_comp_neg, Real.iteratedFDeriv_fourier (N := ⊤) (fun k _ => i k) (c.comp continuous_neg).aestronglyMeasurable le_top]
    exact ⟨_, fun x => VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ x⟩
  have d (j : ℕ) : Falls (iteratedFDeriv ℝ j (𝓕⁻ g)) := by
    induction j with
    | zero => simpa [Falls] using h'
    | succ j ih =>
      obtain ⟨A, a⟩ := b (j + 2)
      have t : ContDiff ℝ 2 (iteratedFDeriv ℝ j (𝓕⁻ g)) := s.iteratedFDeriv_right (WithTop.coe_le_coe.2 le_top)
      have := ih.fderiv (t.differentiable (by simp)) (A := A.toNNReal) <| lipschitzWith_of_nnnorm_fderiv_le
        ((t.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) fun x => by
          refine NNReal.coe_le_coe.1 (le_trans (le_of_eq ?_) ((a x).trans A.le_coe_toNNReal))
          rw [coe_nnnorm, ← norm_iteratedFDeriv_one, fderiv_iteratedFDeriv, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
            norm_iteratedFDeriv_one, norm_fderiv_iteratedFDeriv]
      simpa only [Falls, norm_fderiv_iteratedFDeriv] using this
  let F : 𝓢(V, E) := ⟨𝓕⁻ g, s, fun k j => (d j).pow_le k⟩
  exact ⟨F, rfl, c.fourier_fourierInv_eq ((integrable_norm_iff c.aestronglyMeasurable).1 (by simpa using h.integrable c 0))
    (by simpa [Real.fourierInv_eq_fourier_neg] using (show Integrable (𝓕⁻ g) from F.integrable).comp_neg)⟩

end Schwartz

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup B]

def zr (m : ι → ℤ) : ι → ℝ := fun i => m i

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem zr_apply_eq_intCast (m : ι → ℤ) (i) : zr m i = m i := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem intVector_zero : zr (0 : ι → ℤ) = 0 := by ext; simp

variable (ι) in
theorem exists_summable : ∃ d : ℕ, Summable fun m : ι → ℤ => ((1 + ‖zr m‖) ^ d)⁻¹ := by
  have s : Summable fun m : ℤ => ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    apply Summable.of_nat_of_neg <;> simpa [add_comm] using this
  refine ⟨2 * Fintype.card ι, summable_of_sum_le (c := ∏ _ : ι, ∑' m : ℤ, ((1 + |(m : ℝ)|) ^ 2)⁻¹) (fun _ => by positivity) fun t => ?_⟩
  calc _ ≤ ∑ m ∈ t, ∏ i, ((1 + |(m i : ℝ)|) ^ 2)⁻¹ := sum_le_sum fun m _ => by
        rw [pow_mul, ← inv_pow, ← card_univ, ← prod_const]
        gcongr with i
        exact norm_le_pi_norm (zr m) i
    _ ≤ ∑ m ∈ Fintype.piFinset fun i => t.image (β := ℤ) (· i), ∏ i, ((1 + |(m i : ℝ)|) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (fun m h => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ h) fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [← prod_univ_sum (f := fun _ (m : ℤ) => ((1 + |(m : ℝ)|) ^ 2)⁻¹)]
        gcongr with i
        exact s.sum_le_tsum _ fun _ _ => by positivity

theorem hasSum_residues {L : ℕ} [NeZero L] {f : (ι → ℤ) → B} {s : (ι → Fin L) → B}
    (h : ∀ a : ι → Fin L, HasSum (fun c : ι → ℤ => f fun i => c i * L + a i) (s a)) : HasSum f (∑ a, s a) := by
  let e : (ι → ℤ) ≃ (ι → ℤ) × (ι → Fin L) := (Equiv.piCongrRight fun _ => Int.divModEquiv L).trans (Equiv.arrowProdEquivProdArrow ..)
  have t (a : ι → Fin L) : HasSum (fun p : (ι → ℤ) × (ι → Fin L) => if p.2 = a then f (e.symm p) else 0) (s a) :=
    ((Prod.mk_left_injective a).hasSum_iff fun p n => ite_eq_right fun q => n ⟨p.1, by simp [← q]⟩).1 (by simpa [Function.comp_def] using! h a)
  exact e.symm.hasSum_iff.1 (by simpa using! hasSum_sum (s := univ) fun a _ => t a)

def ee (x : ℝ) : ℂ := 𝐞 x

theorem expTwoPiI_add₄ (x y : ℝ) : ee (x + y) = ee x * ee y := by simp [ee, AddChar.map_add_eq_mul]
@[simp] theorem expTwoPiI_zero₂ : ee 0 = 1 := by simp [ee]
@[simp] theorem norm_expTwoPiI₃ (x : ℝ) : ‖ee x‖ = 1 := by simp [ee]
theorem expTwoPiI_eq (x : ℝ) : ee x = Complex.exp (x * (2 * Real.pi * Complex.I)) := by rw [ee, Real.fourierChar_apply]; push_cast; ring_nf
@[fun_prop] theorem continuous_expTwoPiI₂ : Continuous ee := by rw [funext expTwoPiI_eq]; fun_prop

theorem expTwoPiI_eq_one {x : ℝ} : ee x = 1 ↔ ∃ m : ℤ, x = m := by
  rw [expTwoPiI_eq, Complex.exp_eq_one_iff]
  exact exists_congr fun m => by rw [mul_left_inj' Complex.two_pi_I_ne_zero]; norm_cast

@[simp] theorem expTwoPiI_int (m : ℤ) : ee m = 1 := expTwoPiI_eq_one.2 ⟨m, rfl⟩
theorem expTwoPiI_nat_mul₂ (k : ℕ) (x : ℝ) : ee (k * x) = ee x ^ k := by simp [expTwoPiI_eq, ← Complex.exp_nat_mul, mul_assoc]
theorem expTwoPiI_sum₂ {α : Type*} (s : Finset α) (x : α → ℝ) : ee (∑ a ∈ s, x a) = ∏ a ∈ s, ee (x a) := by simp [expTwoPiI_eq, sum_mul, Complex.exp_sum]

theorem norm_expTwoPiI_sub (x y : ℝ) : ‖ee x - ee y‖ ≤ 8 * |x - y| := by
  have : ee x - ee y = (Complex.exp (Complex.I * ↑(2 * Real.pi * (x - y))) - 1) * ee y := by
    rw [sub_mul, one_mul, expTwoPiI_eq, expTwoPiI_eq, ← Complex.exp_add]; push_cast; ring_nf
  rw [this, norm_mul, norm_expTwoPiI₃, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_mul, Real.norm_of_nonneg Real.two_pi_pos.le]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

omit [DecidableEq ι] in
theorem abs_dot_le (x y : ι → ℝ) : |x ⬝ᵥ y| ≤ Fintype.card ι * (‖x‖ * ‖y‖) :=
  (norm_sum_le_of_le univ fun i _ => norm_mul_le_of_le (norm_le_pi_norm x i) (norm_le_pi_norm y i)).trans (by simp)

theorem sum_expTwoPiI {L : ℕ} (p : L ≠ 0) (m : ℤ) : ∑ c : Fin L, ee (c * (m / L)) = if (L : ℤ) ∣ m then (L : ℂ) else 0 := by
  have n : (L : ℝ) ≠ 0 := by simpa
  have e : ee (m / L) = 1 ↔ (L : ℤ) ∣ m := expTwoPiI_eq_one.trans (exists_congr fun k => by rw [div_eq_iff n, mul_comm]; norm_cast)
  simp only [expTwoPiI_nat_mul₂]
  split_ifs with d
  · simp [e.2 d]
  · rw [Fin.sum_univ_eq_sum_range (ee (m / L) ^ ·), geom_sum_eq (mt e.1 d), ← expTwoPiI_nat_mul₂, mul_div_cancel₀ _ n]; simp

omit [DecidableEq ι] in
theorem integral_expTwoPiI {N : ℝ} (p : 0 < N) (m : ι → ℤ) :
    ∫ x in Metric.closedBall (0 : ι → ℝ) (N / 2), ee (x ⬝ᵥ N⁻¹ • zr m) = if m = 0 then (N : ℂ) ^ Fintype.card ι else 0 := by
  have one (j : ℤ) : ∫ x in Metric.closedBall (0 : ℝ) (N / 2), ee (x * (N⁻¹ * j)) = if j = 0 then (N : ℂ) else 0 := by
    rw [Real.closedBall_eq_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    split_ifs with h
    · simp [h]
    have e (x : ℝ) : ee (x * (N⁻¹ * j)) = Complex.exp ((N⁻¹ * j * (2 * Real.pi * Complex.I)) * x) := by rw [expTwoPiI_eq]; push_cast; ring_nf
    simp only [e]
    rw [integral_exp_mul_complex (by simp [h, p.ne']), ← e, ← e, show (0 + N / 2) * (N⁻¹ * j) = (0 - N / 2) * (N⁻¹ * j) + j by field_simp; ring, expTwoPiI_add₄]
    simp
  simp only [dotProduct, expTwoPiI_sum₂, Pi.smul_apply, zr_apply_eq_intCast, smul_eq_mul]
  rw [closedBall_pi _ (by positivity), volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod fun i x => ee (x * (N⁻¹ * m i))]
  simp [one, prod_ite_zero, funext_iff]

end Grand.Series.Converse

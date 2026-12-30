import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Complex Filter Topology Finset
noncomputable section
namespace MumfordTateTateForms.LG.Sd
variable {t t' : ℂ} {s s' : Fin 4 → ℂ → ℂ} {P η P' η' : Fin 2 → ℂ}

theorem exists_differentiable_div_of_simple_zeros {f D : ℂ → ℂ} (hf : Differentiable ℂ f) (hD : Differentiable ℂ D) (sm : ∀ z, D z = 0 → deriv D z ≠ 0) (hz : ∀ z, D z = 0 → f z = 0) :
    ∃ g, Differentiable ℂ g ∧ ∀ z, f z = g z * D z := by
  classical
  let g : ℂ → ℂ := fun z => if D z = 0 then deriv f z / deriv D z else f z / D z
  refine ⟨g, fun z => ?_, fun z => ?_⟩
  · by_cases c : D z = 0
    · have ds : ∀ {u : ℂ → ℂ}, Differentiable ℂ u → DifferentiableAt ℂ (dslope u z) z := fun hu =>
        ((differentiableOn_dslope univ_mem).2 hu.differentiableOn).differentiableAt univ_mem
      have n0 : dslope D z z ≠ 0 := by rw [dslope_same]; exact sm z c
      refine ((ds hf).div (ds hD) n0).congr_of_eventuallyEq ?_
      filter_upwards [(ds hD).continuousAt.eventually_ne n0] with w hw
      rcases eq_or_ne w z with rfl | wz
      · simp [g, c]
      · have := sub_ne_zero.2 wz
        simp only [Pi.div_apply, dslope_of_ne _ wz, slope_def_field, c, hz z c, sub_zero] at hw ⊢
        have : D w ≠ 0 := fun k => hw (by simp [k])
        simp only [g, this, if_false]; field_simp
    · refine ((hf z).div (hD z) c).congr_of_eventuallyEq ?_
      filter_upwards [(hD z).continuousAt.eventually_ne c] with w hw
      simp [g, hw]
  · by_cases c : D z = 0
    · simp [c, hz z c]
    · simp [g, c]

theorem exists_differentiable_div_prod_translates {D : ℂ → ℂ} (hD : Differentiable ℂ D) (sm : ∀ z, D z = 0 → deriv D z ≠ 0) (a : ℤ → ℂ) (S : Finset ℤ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ap : ∀ j ∈ S, ∀ k ∈ S, ∀ z, D (z + a j) = 0 → D (z + a k) = 0 → j = k) (hz : ∀ j z, D (z + a j) = 0 → f z = 0) :
    ∃ g, Differentiable ℂ g ∧ ∀ z, f z = g z * ∏ j ∈ S, D (z + a j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp⟩
  | insert j S hj ih =>
    obtain ⟨g, hg, e⟩ := ih fun j a k b => ap j (mem_insert_of_mem a) k (mem_insert_of_mem b)
    obtain ⟨g', hg', e'⟩ := exists_differentiable_div_of_simple_zeros (D := fun z => D (z + a j)) hg (by fun_prop) (fun z k => by rw [deriv_comp_add_const]; exact sm _ k) fun z k => by
      have := hz j z k
      rw [e, mul_eq_zero, prod_eq_zero_iff] at this
      refine this.resolve_right fun ⟨l, hl, q⟩ => hj ?_
      rwa [ap j (mem_insert_self _ _) l (mem_insert_of_mem hl) z k q]
    exact ⟨g', hg', fun z => by rw [e, e', prod_insert hj, mul_assoc]⟩

theorem prod_Icc_neg_eq_mul_prod_range (F : ℤ → ℂ) (n : ℕ) : ∏ j ∈ Icc (-n : ℤ) n, F j = F 0 * ∏ k ∈ range n, (F (k + 1) * F (-(k + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ) = insert (n + 1 : ℤ) (insert (-(n + 1) : ℤ) (Icc (-n : ℤ) n)) by ext; simp; omega,
      prod_insert (by simp; omega), prod_insert (by simp), ih, prod_range_succ]
    ring

theorem hasDerivAt_comp_const_mul_complex {f : ℂ → ℂ} {μ z d : ℂ} (a : HasDerivAt f d (μ * z)) : HasDerivAt (fun z => f (μ * z)) (d * μ) z := by
  have := a.comp z ((hasDerivAt_id z).const_mul μ)
  rwa [mul_one] at this
theorem logDeriv_mul_complex {f g : ℂ → ℂ} (z : ℂ) (a : f z ≠ 0) (b : g z ≠ 0) (c : DifferentiableAt ℂ f z) (d : DifferentiableAt ℂ g z) :
    logDeriv (fun z => f z * g z) z = logDeriv f z + logDeriv g z := logDeriv_mul z a b c d
theorem logDeriv_prod_range {f : ℕ → ℂ → ℂ} {z : ℂ} {n : ℕ} (a : ∀ k ∈ range n, f k z ≠ 0) (c : ∀ k, Differentiable ℂ (f k)) :
    logDeriv (fun z => ∏ k ∈ range n, f k z) z = ∑ k ∈ range n, logDeriv (f k) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b := fun k m => a k (range_subset_range.2 n.le_succ m)
    simp only [prod_range_succ, sum_range_succ]
    rw [logDeriv_mul_complex z (prod_ne_zero_iff.2 b) (a n (self_mem_range_succ n)) (by fun_prop) (c n z), ih b]

variable (h : IsSig t s P η)
include h
theorem sigma_sq_eq_sub_root_mul_sq {i} (hi : i ≠ 0) (z) : s i z ^ 2 = s 1 z ^ 2 - rt t i * s 0 z ^ 2 := by
  have := h.q1 z
  have := h.q2 z
  fin_cases i <;> simp_all [rt]
theorem sigma_zero_ne_zero_of_sigma_eq_zero {i z} (hi : i ≠ 0) (e : s i z = 0) : s 0 z ≠ 0 := fun k => by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
  exact h.one_ne i k e
theorem sigma_duplication (z) : s 0 (z + z) = 2 * (s 0 z * s 1 z * s 2 z * s 3 z) := by
  rw [h.dbl]; simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix]; ring
theorem sigma_double_eq_zero {i z} (e : s i z = 0) : s 0 (z + z) = 0 := by
  rw [sigma_duplication h]; fin_cases i <;> simp_all
theorem sigma_add_period_eq_zero {i z} (e : s i z = 0) (m n : ℤ) : s i (z + (m * P 0 + n * P 1)) = 0 := by rw [h.sigma_quasiPeriod_int, e, mul_zero]
theorem vsub {z w} (a : s 0 z = 0) (b : s 0 w = 0) : s 0 (z - w) = 0 := by
  obtain ⟨m, n, rfl⟩ := h.zero _ b
  convert sigma_add_period_eq_zero h a (-m) (-n) using 2; push_cast; ring
theorem sigma_sub_eq_zero_of_zeros {i z w} (a : s i z = 0) (b : s i w = 0) : s 0 (z - w) = 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact vsub h a b
  have e := h.add 0 0 z w
  have p := sigma_sq_eq_sub_root_mul_sq h hi z
  have q := sigma_sq_eq_sub_root_mul_sq h hi w
  rw [a] at p; rw [b] at q
  have : s 0 (z + w) * s 0 (z - w) = 0 := by
    rw [e]; simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix]; linear_combination s 0 w ^ 2 * p - s 0 z ^ 2 * q
  refine (mul_eq_zero.1 this).elim (fun k => ?_) id
  convert vsub h k (sigma_double_eq_zero h b) using 2; ring
theorem deriv_sigma_ne_zero_of_eq_zero {i z} (e : s i z = 0) : deriv (s i) z ≠ 0 := fun d => by
  rcases eq_or_ne i 0 with rfl | hi
  · exact h.simple e d
  have n := sigma_zero_ne_zero_of_sigma_eq_zero h hi e
  have a := h.q1 z
  have b := h.q2 z
  have w1 := h.w1 z
  have w2 := h.w2 z
  have w3 := h.w3 z
  have t0 := h.ne.1
  have t1 := h.ne.2
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at e d hi <;> grind
theorem sigma_add_two_mul_period (i a z) : s i (z + 2 * P a) = exp (2 * η a * (z + P a)) * s i z := by
  obtain ⟨ε, hε, e⟩ := h.per i a
  rw [two_mul (P a), ← add_assoc, e, e, show 2 * η a * (z + P a) = η a * (z + P a + P a / 2) + η a * (z + P a / 2) by ring, exp_add]
  linear_combination exp (η a * (z + P a + P a / 2)) * exp (η a * (z + P a / 2)) * s i z * hε
theorem hasDerivAt_logDeriv_sigma {i z} (e : s i z ≠ 0) : HasDerivAt (logDeriv (s i)) ((![-1, 0, -1, -t] i * s 1 z ^ 2 + ![0, -t, t, t] i * s 0 z ^ 2) / s i z ^ 2) z := by
  have := (((h.an i).deriv z).hasDerivAt).div (h.an i z).hasDerivAt e
  rw [sq (s 1 z), sq (s 0 z), ← h.hs, mul_comm (s i z)]
  exact this

theorem velu (h' : IsSig t' s' P' η') {μ β c ω : ℂ} {n : ℕ} {i i' : Fin 4} {u v : Fin 2 → ℤ} (hP : ∀ a, μ * P a = u a * P' 0 + v a * P' 1)
    (hη : ∀ a, μ * (u a * η' 0 + v a * η' 1) = 2 * β * P a + (2 * n + 1) * η a) (hc : ∀ j : ℤ, |j| ≤ 2 * n → s 0 (j * c) = 0 → j = 0)
    {x y : ℤ} (hL : μ * c = x * P' 0 + y * P' 1) (o : s i ω = 0) (o' : s' i' (μ * ω) = 0) :
    ∃ C, ∀ z, s' i' (μ * z) = C * exp (β * z ^ 2) * s i z * ∏ k ∈ range n, (s i (z + (k + 1) * c) * s i (z - (k + 1) * c)) := by
  have an := h'.an i'
  obtain ⟨g, hg, e⟩ := exists_differentiable_div_prod_translates (h.an i) (fun _ => deriv_sigma_ne_zero_of_eq_zero h) (fun j => j * c) (Icc (-n : ℤ) n) (f := fun z => exp (-(β * z ^ 2)) * s' i' (μ * z)) (by fun_prop)
    (fun j a k b z p q => by
      rw [mem_Icc] at a b
      exact sub_eq_zero.1 (hc _ (abs_le.2 (by omega)) (by convert sigma_sub_eq_zero_of_zeros h p q using 2; push_cast; ring))) fun j z p => by
      obtain ⟨a, b, q⟩ := h.zero _ (sigma_sub_eq_zero_of_zeros h p o)
      refine mul_eq_zero_of_right _ ?_
      convert sigma_add_period_eq_zero h' o' (a * u 0 + b * u 1 - j * x) (a * v 0 + b * v 1 - j * y) using 2
      push_cast; linear_combination μ * q + a * hP 0 + b * hP 1 - j * hL
  have k : ∀ z, ∏ j ∈ Icc (-n : ℤ) n, s i (z + j * c) = s i z * ∏ k ∈ range n, (s i (z + (k + 1) * c) * s i (z - (k + 1) * c)) := fun z => by
    rw [prod_Icc_neg_eq_mul_prod_range]; simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_mul, ← sub_eq_add_neg]
  have cg := hg.continuous
  have := eq_const_of_norm_periodic h.ind hg fun a z => congrArg _ (h.dens ((Icc (-n : ℤ) n).image fun j : ℤ => j * c - ω) (f := fun z => g (z + 2 * P a)) (by fun_prop) cg (fun z hz => by
    have nz : ∏ j ∈ Icc (-n : ℤ) n, s i (z + j * c) ≠ 0 := prod_ne_zero_iff.2 fun j hj p =>
      hz _ (mem_image_of_mem _ hj) (by rw [← add_sub_assoc]; exact sigma_sub_eq_zero_of_zeros h p o)
    have e1 := e (z + 2 * P a)
    have e2 : ∏ j ∈ Icc (-n : ℤ) n, s i (z + 2 * P a + j * c) = exp ((2 * n + 1) * (2 * η a * (z + P a))) * ∏ j ∈ Icc (-n : ℤ) n, s i (z + j * c) := by
      simp only [add_right_comm z (2 * P a), sigma_add_two_mul_period h, prod_mul_distrib]
      congr 1
      rw [prod_Icc_neg_eq_mul_prod_range, prod_congr rfl (g := fun _ => exp (2 * (2 * η a * (z + P a)))) fun k _ => by rw [← exp_add]; congr 1; push_cast; ring,
        prod_const, card_range, ← exp_nat_mul, ← exp_add]
      congr 1; push_cast; ring
    have e3 := h'.per2 i' (2 * u a) (2 * v a) (even_two_mul _) (even_two_mul _) (μ * z)
    rw [show ((2 * u a : ℤ) : ℂ) * P' 0 + (2 * v a : ℤ) * P' 1 = μ * (2 * P a) by push_cast; linear_combination -2 * hP a, ← mul_add] at e3
    rw [e2, e3, one_mul, ← mul_assoc, ← exp_add, show -(β * (z + 2 * P a) ^ 2) + (((2 * u a : ℤ) : ℂ) * η' 0 + (2 * v a : ℤ) * η' 1) * (μ * z + μ * (2 * P a) / 2) =
      (2 * n + 1) * (2 * η a * (z + P a)) + -(β * z ^ 2) by push_cast; linear_combination 2 * (z + P a) * hη a, exp_add, mul_assoc, e z, mul_left_comm] at e1
    exact (mul_right_cancel₀ (mul_ne_zero (exp_ne_zero _) nz) e1).symm) z)
  refine ⟨g 0, fun z => ?_⟩
  have e1 := e z
  rw [this, k, exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)] at e1
  rw [e1]; ring

theorem velu_sum_formula (h' : IsSig t' s' P' η') {μ β C : ℂ} {c : ℕ → ℂ} {n : ℕ} {i i' : Fin 4} (hi : i ≠ 0) (hi' : i' ≠ 0)
    (e : ∀ z, s' i' (μ * z) = C * exp (β * z ^ 2) * s i z * ∏ k ∈ range n, (s i (z + c k) * s i (z - c k))) :
    -μ ^ 2 * rt t' i' = 2 * β - rt t i + 2 * ∑ k ∈ range n, (![0, 0, -1, -t] i * s 1 (c k) ^ 2 + ![0, -t, t, t] i * s 0 (c k) ^ 2) / s i (c k) ^ 2 := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
  obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi'
  have an := h.an i.succ
  have an' := h'.an i'.succ
  have nz : ∀ z, s' i'.succ (μ * z) ≠ 0 → C ≠ 0 ∧ s i.succ z ≠ 0 ∧ ∀ k ∈ range n, s i.succ (z + c k) ≠ 0 ∧ s i.succ (z - c k) ≠ 0 := fun z q => by
    rw [e] at q
    simp only [mul_ne_zero_iff, prod_ne_zero_iff] at q
    exact ⟨q.1.1.1, q.1.2, q.2⟩
  have n0 : s' i'.succ (μ * 0) ≠ 0 := by rw [mul_zero, h'.one.2]; exact one_ne_zero
  have ev : (fun z => logDeriv (s' i'.succ) (μ * z) * μ) =ᶠ[𝓝 0] fun z => β * (2 * z) + logDeriv (s i.succ) z +
      ∑ k ∈ range n, (logDeriv (s i.succ) (z + c k) + logDeriv (s i.succ) (z - c k)) := by
    filter_upwards [(show Continuous fun z => s' i'.succ (μ * z) by have := an'.continuous; fun_prop).continuousAt.eventually_ne n0] with z q
    obtain ⟨a, b, d⟩ := nz z q
    have d1 : HasDerivAt (fun z => s' i'.succ (μ * z)) (deriv (s' i'.succ) (μ * z) * μ) z := hasDerivAt_comp_const_mul_complex (an' (μ * z)).hasDerivAt
    have d2 : HasDerivAt (fun z : ℂ => C * exp (β * z ^ 2)) (C * (exp (β * z ^ 2) * (β * (2 * z)))) z := by
      simpa using (((hasDerivAt_pow 2 z).const_mul β).cexp).const_mul C
    have l : logDeriv (fun z => s' i'.succ (μ * z)) z = logDeriv (s' i'.succ) (μ * z) * μ := by
      rw [logDeriv_apply, d1.deriv, logDeriv_apply]; ring
    rw [← l, funext e, logDeriv_mul_complex (f := fun z => C * exp (β * z ^ 2) * s i.succ z) z (by simp [a, b]) (prod_ne_zero_iff.2 fun k m => mul_ne_zero (d k m).1 (d k m).2)
      (by fun_prop) (by fun_prop), logDeriv_mul_complex (f := fun z => C * exp (β * z ^ 2)) z (by simp [a]) b (by fun_prop) (by fun_prop),
      logDeriv_prod_range (f := fun k z => s i.succ (z + c k) * s i.succ (z - c k)) (fun k m => mul_ne_zero (d k m).1 (d k m).2) (fun k => by fun_prop)]
    congr 1
    · congr 1; rw [logDeriv_apply, d2.deriv]; field_simp
    · refine sum_congr rfl fun k m => ?_
      rw [logDeriv_mul_complex (f := fun z => s i.succ (z + c k)) z (d k m).1 (d k m).2 (by fun_prop) (by fun_prop)]
      simp only [logDeriv_apply, deriv_comp_add_const, deriv_comp_sub_const]
  obtain ⟨-, b, d⟩ := nz 0 n0
  have d1 := ((hasDerivAt_comp_const_mul_complex (hasDerivAt_logDeriv_sigma h' n0)).mul_const μ).congr_of_eventuallyEq ev.symm
  have d2 := (((((hasDerivAt_id (0 : ℂ)).const_mul 2).const_mul β).add (hasDerivAt_logDeriv_sigma h b)).add (HasDerivAt.fun_sum fun k m =>
    ((hasDerivAt_logDeriv_sigma h (d k m).1).comp_add_const 0 (c k)).add ((hasDerivAt_logDeriv_sigma h (d k m).2).comp_sub_const 0 (c k))))
  have q := d1.unique d2
  simp only [mul_zero, zero_add, zero_sub, h.even, h.odd, h.ev1, h.s00, h'.s00, h.o1, h'.o1, h.one.2, h'.one.2, neg_sq, ← two_mul, ← mul_sum] at q
  have r : ∀ (t : ℂ) (i : Fin 3), ![-1, 0, -1, -t] i.succ = -rt t i.succ ∧ ![0, 0, -1, -t] i.succ = -rt t i.succ := fun t i => by fin_cases i <;> simp [rt]
  simp only [(r _ _).1, (r _ _).2] at q ⊢
  linear_combination q

end MumfordTateTateForms.LG.Sd

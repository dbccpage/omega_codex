import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.FlagVarietyLines
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K
open cond
namespace ks
variable (τ n) in
def X : Measure 𝔾 := ((dv τ n).prod (dy τ n)).map fun p => p.1 * p.2
theorem sFinite_flagMeasure (L : LF τ d Kp) : SFinite (X τ n) := by
  have := sFinite_dy L (n := n); have := sFinite_dv L (n := n); unfold X; infer_instance
theorem lint_X (L : LF τ d Kp) {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂X τ n = ∫⁻ v, ∫⁻ y, f (v * y) ∂dy τ n ∂dv τ n := by
  have := sFinite_dy L (n := n)
  rw [X, lintegral_map hf measurable_mul, lintegral_prod _ (hf.fun_comp measurable_mul).aemeasurable]
theorem det_X (L : LF τ d Kp) : ∀ᵐ x ∂X τ n, x.val.det = 1 := by
  have := sFinite_dy L (n := n)
  have hm : MeasurableSet {x : 𝔾 | x.val.det = 1} := meas_det (measurableSet_singleton 1)
  refine (ae_map_iff measurable_mul.aemeasurable hm).2 ((Measure.ae_prod_mem_iff_ae_ae_mem (measurable_mul hm)).2 ?_)
  exact ae_det_v.mono fun v hv => ae_det_y.mono fun y hy => by simp [hv, hy]
theorem u_le {μ ν : 𝔾 → ℝ≥0∞} (h : Dens τ d n μ) (h' : Dens τ d n ν) : ∫⁻ v, (μ v * ν v) ^ (1 / 2 : ℝ) ∂dv τ n ≤ 1 := by
  have := ENNReal.lintegral_mul_norm_pow_le (μ := dv τ n) h.1.1.aemeasurable h'.1.1.aemeasurable one_half_pos.le one_half_pos.le (add_halves 1)
  rw [h.2, h'.2, ENNReal.one_rpow, one_mul] at this
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ one_half_pos.le] using this
theorem half (L : LF τ d Kp) (hh : HerzMajorant τ d n) {μ ν : 𝔾 → ℝ≥0∞} (h : Dens τ d n μ) (h' : Dens τ d n ν) {E : 𝔾 → ℝ≥0∞} (Em : Measurable E)
    (hE : ∀ g y, Uni y → E (g * y) = E g) : ∫⁻ x, (DD n μ x * DD n ν x) ^ (1 / 2 : ℝ) * E x ∂X τ n =
      (∫⁻ v, (μ v * ν v) ^ (1 / 2 : ℝ) * E v ∂dv τ n) * ∫⁻ v, (μ v * ν v) ^ (1 / 2 : ℝ) ∂dv τ n := by
  have hp := isBorelEquivariant_geometricMean h.1 h'.1
  rw [lint_X L ((((measurable_DD h.1.1).fun_mul (measurable_DD h'.1.1)).pow_const _).fun_mul Em), ← lintegral_mul_const _ (hp.1.fun_mul Em)]
  refine lintegral_congr fun v => ?_
  rw [← (hh.1 _ hp v).2, ← lintegral_const_mul _ (hp.1.fun_comp ((measurable_const_mul v).mul_const _))]
  refine lintegral_congr_ae (ae_uni.mono fun y hy => ?_)
  simp only [DD, ENNReal.mul_rpow_of_nonneg _ _ one_half_pos.le, isBorelEquivariant_mul_unipotent h.1 v hy, isBorelEquivariant_mul_unipotent h'.1 v hy, hE v y hy]
  ring
theorem point (L : LF τ d Kp) (hr : St_root τ d n) (hh : HerzMajorant τ d n) (hf : St_flag τ d n) (hc : St_cond τ d n) {q : ℝ} (hq : 2 < q) :
    ∃ C < ∞, ∀ μ ν : 𝔾 → ℝ≥0∞, Dens τ d n μ → Dens τ d n ν → (∫⁻ v, (μ v * ν v) ^ (1 / 2 : ℝ) ∂dv τ n) ^ q ≤
      C * ∫⁻ x, (DD n μ x * DD n ν x) ^ (1 / 2 + (q - 2) / 24) *
        .ofReal (Real.exp (-((q - 2) / (8 * (n + 1))) * ∑ i, |ell τ d n μ i x - ell τ d n ν i x|)) ∂X τ n := by
  obtain ⟨C, hC, hf⟩ := hf (2 / 3) ⟨by norm_num, by norm_num⟩
  have q0 : 0 < q := by linarith
  have q2 : 0 < q - 2 := by linarith
  have hb : 0 ≤ (q - 2) / (2 * q) := by positivity
  refine ⟨(C ^ ((q - 2) / (2 * q)) * (2 * (n + 1)) ^ ((q - 2) / (2 * q))) ^ (q / 2), by finiteness, fun μ ν h h' => ?_⟩
  have m1 := measurable_DD h.1.1
  have m2 := measurable_DD h'.1.1
  have m3 := ell_meas L h.1.1
  have m4 := ell_meas L h'.1.1
  have e1 := half L hh h h' (E := fun _ => 1) measurable_const fun _ _ _ => rfl
  have e2 := (half L hh h h' (E := fun x => .ofReal (Real.exp ((∑ i, |ell τ d n μ i x - ell τ d n ν i x|) / (2 * (n + 1))))) (by fun_prop)
    fun g y hy => by simp only [ell_y hr h.1 _ g hy, ell_y hr h'.1 _ g hy]).trans_le (mul_le_mul' (hc.1 μ ν h h') (u_le h h'))
  have e3 : ∫⁻ x, (DD n μ x * DD n ν x) ^ (1 / 3 : ℝ) ∂X τ n ≤ C := by
    have := ENNReal.lintegral_mul_norm_pow_le (μ := X τ n) (m1.pow_const (2 / 3 : ℝ)).aemeasurable (m2.pow_const (2 / 3 : ℝ)).aemeasurable
      one_half_pos.le one_half_pos.le (add_halves 1)
    rw [lint_X L (m1.pow_const _), lint_X L (m2.pow_const _)] at this
    replace this := this.trans (mul_le_mul' (ENNReal.rpow_le_rpow (hf μ h) one_half_pos.le) (ENNReal.rpow_le_rpow (hf ν h') one_half_pos.le))
    rw [← ENNReal.rpow_add_of_nonneg _ _ one_half_pos.le one_half_pos.le, add_halves, ENNReal.rpow_one] at this
    simpa only [← ENNReal.rpow_mul, show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 3 by norm_num)] using this
  have hol := ENNReal.lintegral_prod_norm_pow_le (μ := X τ n) Finset.univ
    (f := ![fun x => (DD n μ x * DD n ν x) ^ (1 / 3 : ℝ),
      fun x => (DD n μ x * DD n ν x) ^ (1 / 2 : ℝ) * .ofReal (Real.exp ((∑ i, |ell τ d n μ i x - ell τ d n ν i x|) / (2 * (n + 1)))),
      fun x => (DD n μ x * DD n ν x) ^ (1 / 2 + (q - 2) / 24) *
        .ofReal (Real.exp (-((q - 2) / (8 * (n + 1))) * ∑ i, |ell τ d n μ i x - ell τ d n ν i x|))])
    (fun i _ => Measurable.aemeasurable (by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val] <;> fun_prop))
    (p := ![(q - 2) / (2 * q), (q - 2) / (2 * q), 2 / q]) (by simp only [Fin.sum_univ_three, cons_val]; field_simp; ring)
    (fun i _ => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val] <;> positivity)
  simp only [Fin.prod_univ_three, cons_val] at hol
  simp only [mul_one] at e1 e2
  have e4 : ∀ (Y : ℝ≥0∞) (l : ℝ), (Y ^ (1 / 3 : ℝ)) ^ ((q - 2) / (2 * q)) * (Y ^ (1 / 2 : ℝ) * .ofReal (Real.exp (l / (2 * (n + 1))))) ^ ((q - 2) / (2 * q)) *
      (Y ^ (1 / 2 + (q - 2) / 24) * .ofReal (Real.exp (-((q - 2) / (8 * (n + 1))) * l))) ^ (2 / q) = Y ^ (1 / 2 : ℝ) := fun Y l => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hb, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc (_ ^ _), mul_mul_mul_comm, exp_rpow, exp_rpow, exp_add,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      show (q - 2) / (2 * q) * (l / (2 * (n + 1))) + 2 / q * (-((q - 2) / (8 * (n + 1))) * l) = 0 by field_simp; ring, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    congr 1; field_simp; ring
  simp only [e4, e1] at hol
  replace hol := ENNReal.rpow_le_rpow (hol.trans (mul_le_mul_left (mul_le_mul' (ENNReal.rpow_le_rpow e3 hb) (ENNReal.rpow_le_rpow e2 hb)) _)) (half_pos q0).le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (half_pos q0).le, ← ENNReal.rpow_add_of_nonneg _ _ (half_pos q0).le (half_pos q0).le, add_halves,
    ENNReal.mul_rpow_of_nonneg _ _ (half_pos q0).le, ← ENNReal.rpow_mul, show 2 / q * (q / 2) = 1 by field_simp, ENNReal.rpow_one] at hol
theorem shift (hh : HerzMajorant τ d n) {μ : 𝔾 → ℝ≥0∞} (h : Dens τ d n μ) (s : 𝔾) : Dens τ d n fun g => μ (s * g) :=
  ⟨⟨h.1.1.comp (measurable_const_mul s), fun g y t hy => by simpa only [mul_assoc] using h.1.2 (s * g) y t hy⟩, (hh.1 μ h.1 s).1.trans h.2⟩
theorem core (L : LF τ d Kp) (hr : St_root τ d n) (hh : HerzMajorant τ d n) (hf : St_flag τ d n) (hc : St_cond τ d n) {m : Measure (SL (n + 1) K)}
    (hm : IsHaarSLDecomposition τ d n m) {q : ℝ} (hq : 2 < q) :
    ∃ C < ∞, ∀ μ ν : 𝔾 → ℝ≥0∞, Dens τ d n μ → Dens τ d n ν → ∫⁻ s, (∫⁻ v, (μ (s.1 * v) * ν v) ^ (1 / 2 : ℝ) ∂dv τ n) ^ q ∂m ≤ C := by
  wlog q3 : q ≤ 3 generalizing q
  · obtain ⟨C, hC, h3⟩ := this (q := 3) (by norm_num) le_rfl
    refine ⟨C, hC, fun μ ν h h' => le_trans (lintegral_mono fun s => ?_) (h3 μ ν h h')⟩
    exact ENNReal.rpow_le_rpow_of_exponent_ge (u_le (shift hh h s.1) h') (not_le.1 q3).le
  have := hm.1
  have := hm.2.1
  have := sFinite_flagMeasure L (n := n)
  have hθ : 1 / 2 + (q - 2) / 24 ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨A, hA, h1⟩ := point L hr hh hf hc hq
  obtain ⟨B, hB, h2⟩ := hc.2 m hm _ hθ ((q - 2) / (8 * (n + 1))) (div_pos (by linarith) (by positivity))
  obtain ⟨C, hC, h3⟩ := hf _ hθ
  refine ⟨A * (C * B), by finiteness, fun μ ν h h' => (lintegral_mono (μ := m) fun s : SL (n + 1) K => h1 _ ν (shift hh h s.1) h').trans ?_⟩
  have m1 := measurable_DD h.1.1
  have m2 := measurable_DD h'.1.1
  have m3 := ell_meas L h.1.1
  have m4 := ell_meas L h'.1.1
  have m5 := meas_val (K := K) (n := n + 1)
  have e1 : ∀ s x : 𝔾, DD n (fun g => μ (s * g)) x = DD n μ (s * x) := fun s x => by simp only [DD, mul_assoc]
  have e2 : ∀ (s x : 𝔾) i, ell τ d n (fun g => μ (s * g)) i x = ell τ d n μ i (s * x) := fun s x i => by simp only [ell, R, mul_assoc]
  simp only [e1, e2]
  rw [lintegral_const_mul' _ _ hA.ne, lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
  refine mul_le_mul_right (le_trans ?_ (mul_le_mul_left (h3 ν h') B)) A
  rw [← lint_X L (m2.pow_const _), ← lintegral_mul_const _ (m2.pow_const _)]
  refine lintegral_mono_ae ((det_X L).mono fun x hx => ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (h2 μ (fun i => ell τ d n ν i x) h) _)
  rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_mul_right_eq_self (μ := m) _ (⟨x, Units.ext hx⟩ : SL (n + 1) K)⁻¹]
  refine lintegral_congr fun s => ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  ring
theorem scaled (L : LF τ d Kp) (hr : St_root τ d n) (hh : HerzMajorant τ d n) (hf : St_flag τ d n) (hc : St_cond τ d n) {m : Measure (SL (n + 1) K)}
    (hm : IsHaarSLDecomposition τ d n m) {q : ℝ} (hq : 2 < q) {B : ℝ≥0∞} (hB : B ≠ ∞) : ∃ C < ∞, ∀ h h' : SL (n + 1) K → ℝ≥0∞, Measurable h → Measurable h' →
      ∫⁻ x, h x ^ 2 ∂m ≤ B → ∫⁻ x, h' x ^ 2 ∂m ≤ B → ∫⁻ s, (∫⁻ x, h (s * x) * h' x ∂m) ^ q ∂m ≤ C := by
  have := hm.1
  have q0 : 0 < q := by linarith
  obtain ⟨C, hC, h1⟩ := core L hr hh hf hc hm hq
  have hB' : (B * B) ^ (1 / 2 : ℝ) ≠ ∞ := by finiteness
  refine ⟨((B * B) ^ (1 / 2 : ℝ)) ^ q * C, by finiteness, fun h h' a a' b b' => ?_⟩
  have sq : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := fun x => by rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; simp
  by_cases z : ∫⁻ x, h x ^ 2 ∂m = 0 ∨ ∫⁻ x, h' x ^ 2 ∂m = 0
  · have : ∀ s, ∫⁻ x, h (s * x) * h' x ∂m = 0 := fun s => by
      have := ENNReal.lintegral_mul_norm_pow_le (μ := m) ((a.fun_comp (measurable_const_mul s)).pow_const 2).aemeasurable (a'.pow_const 2).aemeasurable
        one_half_pos.le one_half_pos.le (add_halves 1)
      rw [lintegral_mul_left_eq_self (fun x => h x ^ 2) s] at this
      simp only [sq] at this
      rcases z with z | z <;> simpa [z] using this
    simp [this, ENNReal.zero_rpow_of_pos q0]
  obtain ⟨z, z'⟩ := not_or.1 z
  have f := ne_top_of_le_ne_top hB b
  have f' := ne_top_of_le_ne_top hB b'
  obtain ⟨μ, ν, d1, d2, h2⟩ := hh.2 m (fun x => (∫⁻ x, h x ^ 2 ∂m)⁻¹ * h x ^ 2) (fun x => (∫⁻ x, h' x ^ 2 ∂m)⁻¹ * h' x ^ 2) hm (by fun_prop) (by fun_prop)
    (by rw [lintegral_const_mul _ (by fun_prop), ENNReal.inv_mul_cancel z f]) (by rw [lintegral_const_mul _ (by fun_prop), ENNReal.inv_mul_cancel z' f'])
  refine le_trans ?_ (mul_le_mul_right (h1 μ ν d1 d2) _)
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun s => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ q0.le]
  refine ENNReal.rpow_le_rpow (le_trans ?_ (mul_le_mul_right (h2 s) _)) q0.le
  rw [← lintegral_const_mul' _ _ hB']
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ one_half_pos.le, ← sq (h (s * x) * h' x), mul_mul_mul_comm, mul_pow]
  refine ENNReal.rpow_le_rpow (mul_le_mul' (le_trans ?_ (mul_le_mul_left b _)) (le_trans ?_ (mul_le_mul_left b' _))) one_half_pos.le
  · rw [ENNReal.mul_inv_cancel_left z f]
  · rw [ENNReal.mul_inv_cancel_left z' f']
end ks

theorem ks (L : LF τ d Kp) (hs : St_sl τ d n) (hr : St_root τ d n) (hh : HerzMajorant τ d n) (hf : St_flag τ d n) (hc : St_cond τ d n) : KunzeSteinSpecialLinear K n := by
  intro m hm
  obtain ⟨m0, h0⟩ := hs
  have := h0.1
  have := h0.2.2.1
  have c0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure m m0).ne'
  have e : m = (Measure.haarScalarFactor m m0 : ℝ≥0∞) • m0 := Measure.isMulLeftInvariant_eq_smul m m0
  generalize Measure.haarScalarFactor m m0 = c at c0 e
  subst e
  refine ⟨⟨by rw [Measure.inv, Measure.map_smul, Measure.map_inv_eq_self]; exact measurable_inv.aemeasurable⟩, fun q hq => ?_⟩
  have q0 : 0 ≤ q := by linarith
  have c1 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 c0
  obtain ⟨C, hC, h1⟩ := ks.scaled L hr hh hf hc h0 hq (ENNReal.inv_ne_top.2 c1)
  refine ⟨c * (c ^ q * C), by finiteness, fun h h' a a' b b' => ?_⟩
  simp only [lintegral_smul_measure, smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ q0] at b b' ⊢
  rw [lintegral_const_mul' _ _ (by finiteness)]
  rw [mul_comm, ← ENNReal.le_inv_iff_mul_le] at b b'
  exact mul_le_mul_right (mul_le_mul_right (h1 h h' a a' b b') _) _
end GeneralLinearForms.KunzeStein

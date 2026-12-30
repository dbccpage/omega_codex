import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.ProjectionToSpecialLinear
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF nuH nuR)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K
local notation "Γ" => SL (n + 1) K
namespace herz_majorant
open sl
theorem diagonalUnit_mul₅ (s t : Fin (n + 1) → Kˣ) : (dg s * dg t : 𝔾) = dg (s * t) := Units.ext (diagonal_mul_diagonal _ _)
theorem gl_ne {t : Fin (n + 1) → K} (h : ∀ i, t i ≠ 0) : gl n (diagonal t) = dg fun i => Units.mk0 (t i) (h i) := gl_eq rfl
theorem lintegral_da_congr (L : LF τ d Kp) {f g : 𝔾 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (h : ∀ t, f (dg t) = g (dg t)) :
    ∫⁻ a, f a ∂da τ d n = ∫⁻ a, g a ∂da τ d n := by
  rw [lintegral_torusMeasure hf, lintegral_torusMeasure hg]
  exact lintegral_congr_ae ((ae_pi L).mono fun t ht => by simp only [gl_ne ht, h])
theorem lintegral_da_dg_mul (L : LF τ d Kp) (h1 : St_line τ d) (s : Fin (n + 1) → Kˣ) {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f (dg s * a) ∂da τ d n = ∫⁻ a, f a ∂da τ d n := by
  have := sigmaFinite_mulHaar L
  rw [lintegral_torusMeasure hf, lintegral_torusMeasure (f := fun a => f (dg s * a)) (hf.comp (measurable_const_mul _)),
    ← (measurePreserving_pi (fun _ => dm τ d) (fun _ => dm τ d) fun i => ⟨measurable_const_mul (s i).val, h1.1 _ (s i).ne_zero⟩).lintegral_comp
      (f := fun t => f (gl n (diagonal t))) (hf.comp meas_a)]
  refine lintegral_congr_ae ((ae_pi L).mono fun t ht => congrArg f ?_)
  rw [gl_ne ht, diagonalUnit_mul₅]
  exact (gl_eq rfl).symm
variable (τ d) in
def fa (h : 𝔾 → ℝ≥0∞) (g : 𝔾) : ℝ≥0∞ := ∫⁻ a, h (g * a) ∂da τ d n
variable (τ d) in
def fl (h : 𝔾 → ℝ≥0∞) (g : 𝔾) : ℝ≥0∞ := ∫⁻ y, fa τ d h (g * y) ∂dy τ n
variable (L : LF τ d Kp) {h : GL (Fin (n + 1)) K → ℝ≥0∞} (hh : Measurable h)
include L hh
theorem measurable_fa : Measurable (fa τ d h) := by
  have := sFinite_da (n := n) L
  exact Measurable.lintegral_prod_right (f := fun g a : 𝔾 => h (g * a)) (hh.comp measurable_mul)
theorem measurable_fl : Measurable (fl τ d h) := by
  have := sFinite_dy (n := n) L
  exact Measurable.lintegral_prod_right (f := fun g a : 𝔾 => fa τ d h (g * a)) ((measurable_fa L hh).comp measurable_mul)
theorem ty_rho_fl (h1 : St_line τ d) (h2 : St_uni τ d n) : IsBorelEquivariant d n (rho n) (fl τ d h) := by
  refine ⟨measurable_fl L hh, fun g y t hy => ?_⟩
  have e1 := lintegral_map (μ := dy τ n) ((measurable_fa L hh).comp (measurable_const_mul g)) (measurable_const_mul y)
  have e2 := lintegral_map (μ := dy τ n) ((measurable_fa L hh).comp (measurable_const_mul (g * y)))
    (g := fun y => dg t * y * (dg t)⁻¹) ((measurable_const_mul _).mul_const _)
  rw [h2.1 y hy] at e1
  rw [h2.2.2.1 t, lintegral_smul_measure, smul_eq_mul] at e2
  simp only [Function.comp, ← mul_assoc] at e1 e2
  have e3 : ∀ i, -rho n i - rho n i = -2 * rho n i := fun i => by ring
  simp only [fl, e3]
  rw [e1, e2]
  refine lintegral_congr fun y' => ?_
  rw [fa, fa, ← lintegral_da_dg_mul L h1 t (f := fun a => h (g * y * dg t * y' * (dg t)⁻¹ * a)) (hh.comp (measurable_const_mul _))]
  simp only [mul_assoc, inv_mul_cancel_left]
theorem lintegral_flagDensity (h3 : BigCellIntegrationFormula τ d n) (g : 𝔾) : ∫⁻ v, fl τ d h (g * v) ∂dv τ n = ∫⁻ x, h x ∂nu d τ := by
  have := nuH L (n + 1)
  rw [← lintegral_mul_left_eq_self h g, h3 (fun x => h (g * x)) (hh.comp (measurable_const_mul g))]
  simp only [fl, fa, mul_assoc]
theorem fl_ne_zero (h3 : BigCellIntegrationFormula τ d n) (h0 : ∀ g, h g ≠ 0) (g : 𝔾) : fl τ d h g ≠ 0 := fun e => by
  have := nuH L (n + 1)
  have e1 := (lintegral_eq_zero_iff ((measurable_fa L hh).comp (measurable_const_mul g))).1 e
  have e2 : ∫⁻ _y, ∫⁻ _a, 1 ∂da τ d n ∂dy τ n = 0 := by
    refine (lintegral_congr_ae (e1.mono fun y hy => ?_)).trans lintegral_zero
    exact (lintegral_congr_ae (((lintegral_eq_zero_iff (hh.comp (measurable_const_mul (g * y)))).1 hy).mono fun a ha => (h0 _ ha).elim)).trans lintegral_zero
  have e3 := h3 (fun _ => 1) measurable_const
  rw [e2] at e3
  simp [NeZero.ne] at e3
theorem cs {h' : 𝔾 → ℝ≥0∞} (hh' : Measurable h') (s v : 𝔾) :
    ∫⁻ y, ∫⁻ a, (h (s * (v * y * a)) * h' (v * y * a)) ^ (1 / 2 : ℝ) ∂da τ d n ∂dy τ n ≤ (fl τ d h (s * v) * fl τ d h' v) ^ (1 / 2 : ℝ) := by
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← mul_assoc]
  refine le_trans (lintegral_mono fun y => ?_) (ENNReal.lintegral_mul_norm_pow_le ((measurable_fa L hh).comp (measurable_const_mul _)).aemeasurable
    ((measurable_fa L hh').comp (measurable_const_mul _)).aemeasurable (by norm_num) (by norm_num) (by norm_num))
  exact ENNReal.lintegral_mul_norm_pow_le (hh.comp (measurable_const_mul _)).aemeasurable
    (hh'.comp (measurable_const_mul _)).aemeasurable (by norm_num) (by norm_num) (by norm_num)
omit hh in
theorem inv (h1 : St_line τ d) (h2 : St_uni τ d n) (h3 : BigCellIntegrationFormula τ d n) {f : 𝔾 → ℝ≥0∞} (hf : IsBorelEquivariant d n (rho n) f) :
    ∃ c, ∀ g, ∫⁻ v, f (g * v) ∂dv τ n = c := by
  have := nuH L (n + 1)
  obtain ⟨k, k0, km, k1⟩ := exists_pos_lintegral_lt_of_sigmaFinite (nu (n := n + 1) d τ) (ε := ∞) (by simp)
  have km' : Measurable fun g => (k g : ℝ≥0∞) := km.coe_nnreal_ennreal
  have T := ty_rho_fl L km' h1 h2
  have qm : Measurable fun g => (k g : ℝ≥0∞) * (f g / fl τ d (fun g => (k g : ℝ≥0∞)) g) := km'.mul (hf.1.div T.1)
  refine ⟨_, fun g => Eq.trans ?_ (lintegral_flagDensity L qm h3 g)⟩
  refine lintegral_congr_ae ((ae_lt_top (T.1.comp (measurable_const_mul g)) ((lintegral_flagDensity L km' h3 g).trans_lt k1).ne).mono fun v hv => ?_)
  refine (ENNReal.mul_div_cancel (fl_ne_zero L km' h3 (fun g => by simpa using (k0 g).ne') (g * v)) hv.ne).symm.trans ?_
  refine (lintegral_mul_const _ ((measurable_fa L km').comp (measurable_const_mul _))).symm.trans (lintegral_congr_ae (ae_uni.mono fun y hy => ?_))
  refine (lintegral_mul_const _ (km'.comp (measurable_const_mul _))).symm.trans
    (lintegral_da_congr L ((km'.comp (measurable_const_mul _)).mul_const _) (qm.comp (measurable_const_mul _)) fun t => ?_)
  simp only [Function.comp]
  rw [hf.2 _ y t hy, T.2 _ y t hy, ENNReal.mul_div_mul_left]
  · exact Finset.prod_ne_zero_iff.2 fun i _ => (ENNReal.rpow_pos (pos_iff_ne_zero.2 (md_ne_zero_of_ne_zero (t i).ne_zero)) (md_apply_ne_top _)).ne'
  · exact ENNReal.prod_ne_top fun i _ => ENNReal.rpow_ne_top_of_ne_zero (md_ne_zero_of_ne_zero (t i).ne_zero) (md_apply_ne_top _)
end herz_majorant

open sl herz_majorant in
theorem herz_majorant (L : LF τ d Kp) (h1 : St_line τ d) (h2 : St_uni τ d n) (h3 : BigCellIntegrationFormula τ d n) : HerzMajorant τ d n := by
  refine ⟨fun f hf g => ?_, fun m h h' hm hh hh' i1 i2 => ?_⟩
  · obtain ⟨c, hc⟩ := herz_majorant.inv L h1 h2 h3 hf
    have e : ∫⁻ v, f v ∂dv τ n = c := by simpa only [one_mul] using hc 1
    refine ⟨(hc g).trans e.symm, ?_⟩
    rw [e, ← hc (g * (w0 n)⁻¹), ← h2.2.1, lintegral_map (f := fun v => f (g * (w0 n)⁻¹ * v)) (hf.1.comp (measurable_const_mul _))
      ((measurable_const_mul _).mul_const _)]
    simp only [mul_assoc, inv_mul_cancel_left]
  obtain ⟨β, hβ, b1⟩ := beta L
  have Q : ∀ φ : Γ → ℝ≥0∞, Measurable φ → ∫⁻ s, φ s ∂m = ∫⁻ g : 𝔾, φ (p g) * β g.val.det ∂nu d τ := fun φ hφ => by
    have e : ∫⁻ s, φ (p s.1) ∂m = ∫⁻ g : 𝔾, φ (p (p g).1) * β g.val.det ∂nu d τ := (hm.2.2.2 _ (hφ.comp p_cont.measurable)).2 β hβ b1
    simpa only [p_val] using e
  have M : ∀ φ : Γ → ℝ≥0∞, Measurable φ → Measurable fun g : 𝔾 => φ (p g) * β g.val.det := fun φ hφ =>
    (hφ.comp p_cont.measurable).mul (hβ.comp meas_det)
  have De : ∀ φ : Γ → ℝ≥0∞, Measurable φ → ∫⁻ s, φ s ∂m = 1 → Dens τ d n (fl τ d fun g : 𝔾 => φ (p g) * β g.val.det) := fun φ hφ i =>
    ⟨ty_rho_fl L (M φ hφ) h1 h2, by simpa only [one_mul, ← Q φ hφ, i] using lintegral_flagDensity L (M φ hφ) h3 1⟩
  refine ⟨_, _, De h hh i1, De h' hh' i2, fun s => ?_⟩
  have hφ : Measurable fun x => (h (s * x) * h' x) ^ (1 / 2 : ℝ) := ((hh.comp (measurable_const_mul s)).mul hh').pow_const _
  rw [Q _ hφ, h3 _ (M _ hφ)]
  refine lintegral_mono fun v => le_trans (le_of_eq ?_) (cs L (M h hh) (M h' hh') s.1 v)
  refine lintegral_congr fun y => lintegral_congr fun a => ?_
  rw [p_mul, det_l, mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ (_ * _) (by norm_num), ← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
end GeneralLinearForms.KunzeStein

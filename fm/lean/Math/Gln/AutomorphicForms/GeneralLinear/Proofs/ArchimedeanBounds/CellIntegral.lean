import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.ConvolutionBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_step
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound
theorem tsum_pi (a : ℤ → ℝ≥0∞) (n : ℕ) : ∑' l : Fin n → ℤ, ∏ i, a (l i) = (∑' z, a z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq, ENNReal.tsum_prod', pow_succ', ← ih, ← ENNReal.tsum_mul_right]
    congr 1; ext z
    rw [← ENNReal.tsum_mul_left]; congr 1; ext l
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem tsum_fin (ε : ℝ) (hε : 0 < ε) : ∑' z : ℤ, ENNReal.ofReal (Real.exp (-ε * |(z : ℝ)|)) ≠ ⊤ := by
  have h : Summable fun n : ℕ => Real.exp (n * (-ε)) := Real.summable_exp_nat_mul_iff.2 (by linarith)
  have : Summable fun z : ℤ => Real.exp (-ε * |(z : ℝ)|) :=
    Summable.of_nat_of_neg (by simpa [mul_comm] using h) (by simpa [mul_comm] using h)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) this]; simp

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem sqrtModulus_eq_exp_sum_log (t : Fin n → 𝕜ˣ) : dh t = Real.exp (∑ i : Fin n, (((n : ℝ) - 1) / 2 - i.val) * Real.log ‖(t i).val‖) := by
  rw [dh, Real.exp_sum]; congr 1; ext i
  rw [Real.rpow_def_of_pos (by simp), mul_comm]
theorem continuous_diagonalUnits : Continuous (dg : (Fin n → 𝕜ˣ) → GL (Fin n) 𝕜) := by
  rw [Units.continuous_iff]
  constructor
  · exact Continuous.matrix_diagonal (by fun_prop)
  · exact Continuous.matrix_diagonal (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i))
def tau (l : Fin n → ℤ) (i : Fin n) : 𝕜ˣ := Units.mk0 ((Real.exp (l i) : ℝ) : 𝕜) (by simp)
theorem tau_log (l : Fin n → ℤ) (i) : Real.log ‖(tau (𝕜 := 𝕜) l i).val‖ = l i := by simp [tau]

theorem cover (hm : ReductionTheory.St_mat) (iw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) : ∃ Ω : Set (GL (Fin n) 𝕜), IsCompact Ω ∧ ∀ g : GL (Fin n) 𝕜, ∃ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜) (l : Fin n → ℤ),
    Uni y ∧ IsUnitaryGL o ∧ g = y * (dg t * o) ∧ (∀ i, |Real.log ‖(t i).val‖ - l i| ≤ 1) ∧ dg (tau l)⁻¹ * g ∈ UnipotentSaturation₂ Ω := by
  have hS : IsCompact {u : 𝕜ˣ | Real.log ‖u.val‖ ∈ Set.Icc (0 : ℝ) 1} := by
    have : {u : 𝕜ˣ | Real.log ‖u.val‖ ∈ Set.Icc (0 : ℝ) 1} = Units.val ⁻¹' (Metric.closedBall 0 (Real.exp 1) ∩ {x | 1 ≤ ‖x‖}) := by
      ext u
      have : 0 < ‖u.val‖ := by simp
      simp [Real.log_le_iff_le_exp this, Real.log_nonneg_iff this, and_comm]
    rw [this, Units.isEmbedding_val₀.isInducing.isCompact_preimage_iff]
    · exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    · rintro x ⟨-, hx⟩
      have hx : 1 ≤ ‖x‖ := hx
      exact ⟨Units.mk0 x (by rintro rfl; norm_num at hx), rfl⟩
  refine ⟨(fun p : (Fin n → 𝕜ˣ) × GL (Fin n) 𝕜 => dg p.1 * p.2) '' ((Set.pi Set.univ fun _ => _) ×ˢ {o | IsUnitaryGL o}),
    ((isCompact_univ_pi fun _ => hS).prod (iw 𝕜 n).1).image ((continuous_diagonalUnits.comp continuous_fst).mul continuous_snd), fun g => ?_⟩
  obtain ⟨y, t, o, hy, ho, e, -⟩ := (iw 𝕜 n).2.2.2.1 g (AdaptedFunctions.sz g) fun a b => by
    have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
      (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
    unfold AdaptedFunctions.sz; constructor <;> linarith [norm_nonneg (g.val a b), norm_nonneg (g.inv a b)]
  set l : Fin n → ℤ := fun i => ⌊Real.log ‖(t i).val‖⌋
  have hl : ∀ i, Real.log ‖(t i).val‖ - l i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨by linarith [Int.floor_le (Real.log ‖(t i).val‖)], by linarith [Int.lt_floor_add_one (Real.log ‖(t i).val‖)]⟩
  refine ⟨y, t, o, l, hy, ho, by rw [e, mul_assoc], fun i => abs_le.2 ⟨by linarith [(hl i).1], (hl i).2⟩, ?_⟩
  obtain ⟨y', hy', e'⟩ := uni_conj hm (tau l)⁻¹ y hy
  refine ⟨y'⁻¹, ((hm 𝕜 n).z0 _).1.2 (((hm 𝕜 n).qs 0).2.2 _ (((hm 𝕜 n).z0 _).1.1 hy')), ((tau l)⁻¹ * t, o), ⟨fun i _ => ?_, ho⟩, ?_⟩
  · have := hl i
    simp only [Set.mem_setOf_eq, Pi.mul_apply, Pi.inv_apply, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
    rw [Real.log_mul (by simp) (by simp), Real.log_inv, tau_log]; convert this using 1; ring
  · simp only [(hm 𝕜 n).dg.1, e, ← mul_assoc, e']; simp

theorem uni_mul_mem_NS_iff (hm : ReductionTheory.St_mat) (Ω : Set (GL (Fin n) 𝕜)) (y g) (hy : Uni y) : y * g ∈ UnipotentSaturation₂ Ω ↔ g ∈ UnipotentSaturation₂ Ω := by
  have q := (hm 𝕜 n).qs 0
  have z := fun g => ((hm 𝕜 n).z0 g).1
  constructor
  · rintro ⟨y', h', h⟩; exact ⟨y' * y, (z _).2 (q.2.1 _ _ ((z _).1 h') ((z _).1 hy)), by rwa [mul_assoc]⟩
  · rintro ⟨y', h', h⟩; exact ⟨y' * y⁻¹, (z _).2 (q.2.1 _ _ ((z _).1 h') (q.2.2 _ ((z _).1 hy))), by simpa [mul_assoc]⟩

theorem cell (hm : ReductionTheory.St_mat) (iw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (cof : PoincareParseval.St_cof) (lam : Measure (GL (Fin n) 𝕜)) (hq : UnipotentQuotientMeasureProperties lam) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : GL (Fin n) 𝕜 → ℝ≥0∞) (B : ℝ≥0∞), IsLeftUnipotentInvariant F →
    (∀ (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜), IsUnitaryGL o → F (dg t * o) ≤ B * ENNReal.ofReal (Real.exp (∑ i : Fin n, (2 * dd 𝕜 * ((((n : ℝ) - 1) / 2 - i.val) * Real.log ‖(t i).val‖) - ε * |Real.log ‖(t i).val‖|)))) →
    ∫⁻ g, F g ∂lam ≤ C * B := by
  obtain ⟨Ω, hΩ, hc⟩ := cover (𝕜 := 𝕜) (n := n) hm iw
  have hN : MeasurableSet (UnipotentSaturation₂ Ω) := ((cof 𝕜 n).2.2.1 Ω hΩ).measurableSet
  set K : ℝ := ∑ i : Fin n, (2 * dd 𝕜 * |((n : ℝ) - 1) / 2 - i.val| + ε)
  refine ⟨ENNReal.ofReal (Real.exp K) * lam (UnipotentSaturation₂ Ω) * (∑' z : ℤ, ENNReal.ofReal (Real.exp (-ε * |(z : ℝ)|))) ^ n,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (hq.fin Ω hΩ).ne) (ENNReal.pow_ne_top (tsum_fin ε hε)), fun F B hF h => ?_⟩
  set c : (Fin n → ℤ) → ℝ≥0∞ := fun l => ENNReal.ofReal (Real.exp (K + ∑ i : Fin n, (2 * dd 𝕜 * ((((n : ℝ) - 1) / 2 - i.val) * l i) - ε * |(l i : ℝ)|)))
  set χ : GL (Fin n) 𝕜 → ℝ≥0∞ := (UnipotentSaturation₂ Ω).indicator 1
  have hχ : Measurable χ := measurable_one.indicator hN
  calc _ ≤ ∫⁻ g, ∑' l : Fin n → ℤ, B * c l * χ (dg (tau l)⁻¹ * g) ∂lam := by
        refine lintegral_mono fun g => ?_
        obtain ⟨y, t, o, l, hy, ho, e, hl, hg⟩ := hc g
        refine le_trans ?_ (ENNReal.le_tsum l)
        simp only [χ, Set.indicator_of_mem hg, Pi.one_apply, mul_one]
        rw [e, hF y _ hy]
        refine (h t o ho).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (((n : ℝ) - 1) / 2 - i.val) * (Real.log ‖(t i).val‖ - l i) ≤ |((n : ℝ) - 1) / 2 - i.val| :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hl i))
        have h2 : |(l i : ℝ)| ≤ |Real.log ‖(t i).val‖| + 1 := by
          have := abs_sub_abs_le_abs_sub (l i : ℝ) (Real.log ‖(t i).val‖); rw [abs_sub_comm] at this; linarith [hl i]
        have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * dd 𝕜 by positivity)
        nlinarith
    _ = ∑' l : Fin n → ℤ, B * c l * (ENNReal.ofReal (dh (tau (𝕜 := 𝕜) l)⁻¹ ^ (2 * dd 𝕜)) * lam (UnipotentSaturation₂ Ω)) := by
        rw [lintegral_tsum fun l => by fun_prop]
        congr 1; ext l
        rw [lintegral_const_mul _ (by fun_prop), hq.tor χ hχ (fun y g hy => by simp only [χ, Set.indicator, uni_mul_mem_NS_iff hm Ω y g hy]; rfl), lintegral_indicator_one hN]
    _ = _ := by
        rw [← tsum_pi, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        congr 1; ext l
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
        have : c l * ENNReal.ofReal (dh (tau (𝕜 := 𝕜) l)⁻¹ ^ (2 * dd 𝕜)) = ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (Real.exp (∑ i, -ε * |(l i : ℝ)|)) := by
          rw [sqrtModulus_eq_exp_sum_log, ← Real.exp_nat_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
          congr 2
          rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
          congr 2; ext i
          simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, Real.log_inv, tau_log]; push_cast; ring
        calc _ = B * (c l * ENNReal.ofReal (dh (tau (𝕜 := 𝕜) l)⁻¹ ^ (2 * dd 𝕜))) * lam (UnipotentSaturation₂ Ω) := by ring
          _ = _ := by rw [this]; ring

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_step

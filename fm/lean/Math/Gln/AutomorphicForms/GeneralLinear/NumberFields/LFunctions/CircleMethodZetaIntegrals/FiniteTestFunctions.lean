import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicTensorProducts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FourierSupport
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.NearIdentity

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace BoundAtInfinity
open Grand.Jacquet LocalTensorProducts FinitePlaceFourierBounds
variable {v : Place E}

def bal (ρ : ℝ) (x : Mv r v) : ℂ := if ‖x‖ ≤ ρ then localAdditiveCharacter₂ 1 v (of x).trace else 0
def Triv (ρ : ℝ) (y : Mv r v) : Prop := ∀ x : Mv r v, ‖x‖ ≤ ρ → localAdditiveCharacter₂ 1 v (of x * (1 - of y)).trace = 1

theorem waveAt_eq_one_of_norm_le_one {x : Loc v} (h : ‖x‖ ≤ 1) : localAdditiveCharacter₂ 1 v x = 1 := by rw [← psi_eq, psi_at h]; rfl

theorem ball_add {ρ : ℝ} {d : Mv r v} (hd : ‖d‖ ≤ ρ) (x : Mv r v) : ‖x + d‖ ≤ ρ ↔ ‖x‖ ≤ ρ :=
  ⟨fun h => by
    have := IsUltrametricDist.norm_add_le_max (x + d) (-d); simp only [add_neg_cancel_right, norm_neg] at this
    exact this.trans (max_le h hd), fun h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h hd)⟩

theorem isStep_bal {ρ : ℝ} (hρ : 0 < ρ) : IsStep (bal (r := r) (v := v) ρ) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_,
    HasCompactSupport.intro (isCompact_closedBall (0 : Mv r v) ρ) fun x hx => if_neg (by simpa using hx)⟩
  filter_upwards [Metric.closedBall_mem_nhds x (lt_min hρ one_pos)] with y hy
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by abel⟩
  have hd : ‖d‖ ≤ ρ ∧ ‖d‖ ≤ 1 := by simpa using hy
  have : ‖(of d).trace‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => (entry_le d i i).trans hd.2
  simp only [bal, ball_add hd.1]
  rw [← of_add_of, trace_add, AddChar.map_add_eq_mul, waveAt_eq_one_of_norm_le_one this, mul_one]

theorem ft_bal_eq_ite (ρ : ℝ) (y : Mv r v) : ft (bal ρ) y = if Triv ρ y then (volume.real {x : Mv r v | ‖x‖ ≤ ρ} : ℂ) else 0 := by
  have e : ft (bal ρ) y = ∫ x : Mv r v, if ‖x‖ ≤ ρ then localAdditiveCharacter₂ 1 v (of x * (1 - of y)).trace else 0 := by
    rw [ft]; congr 1; funext x
    simp only [bal, psi_eq]
    split_ifs
    · rw [← AddChar.map_add_eq_mul, mul_sub, mul_one, trace_sub, sub_eq_add_neg]
    · simp
  split_ifs with h
  · have := integral_indicator (μ := volume) (f := fun _ => (1 : ℂ)) (meas_ball (r := r) v ρ)
    simp only [Set.indicator, Set.mem_ofPred_eq] at this
    rw [e, show (volume.real {x : Mv r v | ‖x‖ ≤ ρ} : ℂ) = ∫ _ in {x : Mv r v | ‖x‖ ≤ ρ}, (1 : ℂ) by simp, ← this]
    congr 1; funext x
    split_ifs with hx
    exacts [h x hx, rfl]
  · simp only [Triv, not_forall] at h
    obtain ⟨d, hd, h⟩ := h
    by_contra h0
    refine h ((mul_eq_right₀ h0).1 ?_)
    rw [e, ← integral_const_mul, eq_comm, ← integral_add_right_eq_self _ d]
    congr 1; funext x
    simp only [ball_add hd]
    split_ifs
    · rw [← of_add_of, add_mul, trace_add, AddChar.map_add_eq_mul, mul_comm]
    · simp

theorem closed_triv (ρ : ℝ) : IsClosed {y : Mv r v | Triv ρ y} := by
  simp only [Triv, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (continuous_localAdditiveCharacter₂.comp (by fun_prop)) continuous_const

theorem triv_near {ρ : ℝ} (hρ : 0 < ρ) {y : Mv r v} (h : dist y (of.symm 1) ≤ ρ⁻¹) : Triv ρ y := fun x hx => by
  rw [dist_eq_norm'] at h
  have := norm_trace_le hx h
  rw [mul_inv_cancel₀ hρ.ne', ← of_sub_of, Equiv.apply_symm_apply] at this
  exact waveAt_eq_one_of_norm_le_one this

theorem exists_test (v : Place E) {P : GL (Fin r) (Loc v) → Prop} (hP : ∀ᶠ k in 𝓝 1, k ∈ maximalCompact r v ∧ P k) :
    ∃ Ψ : Mv r v → ℂ, IsStep Ψ ∧ Measurable (ft Ψ) ∧ (∀ y, ft Ψ y ≠ 0 → ∃ k, (k ∈ maximalCompact r v ∧ P k) ∧ k.1 = of y) ∧
      ∫ k, ft Ψ (of.symm k.1) ∂muAt r v = 1 ∧ ∫⁻ k, ‖ft Ψ (of.symm k.1)‖ₑ ∂muAt r v ≤ 1 := by
  obtain ⟨δ, hδ', hδ⟩ := (((eventually_entries hP).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  replace hδ : 0 < δ := hδ
  obtain ⟨x₀, hx₀⟩ := localAdditiveCharacter₂_ne_one (v := v) (one_ne_zero (α := E))
  have hx : 0 < ‖x₀‖ := norm_pos_iff.2 fun h => hx₀ (by simp [h])
  set ρ := ‖x₀‖ / δ with hρ'
  have hρ : 0 < ρ := by positivity
  have hin : ∀ y : Mv r v, Triv ρ y → ∃ k, (k ∈ maximalCompact r v ∧ P k) ∧ k.1 = of y := fun y hy => hδ' _ fun i j => by
    by_contra hc
    push Not at hc
    have h0 : (1 - of y) i j ≠ 0 := by
      intro h; rw [← neg_sub, Matrix.neg_apply, h] at hc; simp at hc; linarith
    have := hy (Pi.single j (Pi.single i (x₀ / (1 - of y) i j))) (by
      rw [Pi.norm_single, Pi.norm_single, norm_div, ← neg_sub, Matrix.neg_apply, norm_neg, hρ']; gcongr)
    refine hx₀ ?_
    convert this using 2
    generalize (1 - of y) = z at h0
    simp [trace, mul_apply, Pi.single_apply, ite_apply, h0]
  set U : Set (GL (Fin r) (Loc v)) := {k | Triv ρ (of.symm k.1)}
  have hc : Continuous fun k : GL (Fin r) (Loc v) => (of.symm k.1 : Mv r v) := LocalHaarMeasure.openEmb.continuous
  have hU : MeasurableSet U := ((closed_triv ρ).preimage hc).measurableSet
  have h1 : muAt r v U ≠ ⊤ := by
    refine ((measure_mono fun k hk => ?_).trans_lt (LocalHaarMeasure.one.trans_lt ENNReal.one_lt_top)).ne
    obtain ⟨k', h, e⟩ := hin _ hk
    exact (Units.ext e : k' = k) ▸ h.1
  have h2 : muAt r v U ≠ 0 := by
    refine (Measure.measure_pos_of_mem_nhds _ (x := 1) ?_).ne'
    filter_upwards [hc.continuousAt.eventually (Metric.closedBall_mem_nhds _ (inv_pos.2 hρ))] with k hk
    exact triv_near hρ hk
  have hb : {x : Mv r v | ‖x‖ ≤ ρ} = Metric.closedBall 0 ρ := by ext; simp
  have h3 : 0 < volume.real {x : Mv r v | ‖x‖ ≤ ρ} := by
    rw [hb]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ hρ).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  have h4 : 0 < (muAt r v).real U := ENNReal.toReal_pos h2 h1
  have e : ft (fun x => ((volume.real {x : Mv r v | ‖x‖ ≤ ρ} * (muAt r v).real U)⁻¹ : ℝ) * bal ρ x) =
      {y : Mv r v | Triv ρ y}.indicator fun _ => ((((muAt r v).real U)⁻¹ : ℝ) : ℂ) := by
    funext y
    have : ∀ c : ℂ, ft (fun x => c * bal ρ x) y = c * ft (bal ρ) y := fun c => by simp only [ft, mul_assoc, integral_const_mul]
    rw [this, ft_bal_eq_ite, Set.indicator]
    simp only [Set.mem_ofPred_eq]
    split_ifs
    · norm_cast; field_simp
    · simp
  have hs := isStep_bal (r := r) (v := v) hρ
  refine ⟨fun x => ((volume.real {x : Mv r v | ‖x‖ ≤ ρ} * (muAt r v).real U)⁻¹ : ℝ) * bal ρ x, ⟨(IsLocallyConstant.const _).mul hs.1, hs.2.mul_left⟩, e ▸ measurable_const.indicator (closed_triv ρ).measurableSet, ?_⟩
  rw [e]
  refine ⟨fun y hy => hin y (Set.mem_of_indicator_ne_zero hy), ?_, ?_⟩
  · change ∫ k, U.indicator (fun _ => ((((muAt r v).real U)⁻¹ : ℝ) : ℂ)) k ∂_ = 1
    rw [integral_indicator hU, setIntegral_const, Complex.real_smul]
    norm_cast; field_simp
  · change ∫⁻ k, ‖U.indicator (fun _ => ((((muAt r v).real U)⁻¹ : ℝ) : ℂ)) k‖ₑ ∂_ ≤ 1
    simp only [enorm_indicator_eq_indicator_enorm]
    rw [lintegral_indicator hU, setLIntegral_const, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos h4, ofReal_measureReal h1, ENNReal.inv_mul_cancel h2 h1]

theorem placeNormNegPow_apply_ne_zero (s : ℂ) : placeNormNegPow v s ≠ 0 := by
  have : pnorm v ≠ 0 := by have := pnorm_pos v; exact_mod_cast this.ne'
  simp [placeNormNegPow, this]

theorem differentiable_placeNormNegPow : Differentiable ℂ (placeNormNegPow v) := by
  have : (pnorm v : ℂ) ≠ 0 := by have := pnorm_pos v; exact_mod_cast this.ne'
  exact differentiable_neg.const_cpow (.inl this)

theorem diff_pol (β : Multiset ℂ) : Differentiable ℂ (pol β) := by
  induction β using Multiset.induction_on with
  | empty => exact differentiable_const (1 : ℂ)
  | cons z β ih =>
    have : pol (z ::ₘ β) = fun X => (1 - z * X) * pol β X := by funext X; simp [pol]
    rw [this]; fun_prop

theorem diff_g {α : Place E → Fin r → ℂ} {β : Multiset ℂ} {g : ℂ → ℂ} (h : IsLocal v α β g) : Differentiable ℂ fun s => g (placeNormNegPow v s) := by
  obtain ⟨c, δ, -, hg⟩ := h.shape
  have : (pnorm v : ℂ) ≠ 0 := by have := pnorm_pos v; exact_mod_cast this.ne'
  simp only [hg _ (placeNormNegPow_apply_ne_zero _)]
  exact ((differentiable_placeNormNegPow.zpow (.inl placeNormNegPow_apply_ne_zero)).const_mul c).mul
    ((diff_pol _).comp ((differentiable_placeNormNegPow.const_mul _).inv fun s => mul_ne_zero this (placeNormNegPow_apply_ne_zero s)))

theorem yl_eq_smul_of_principal_invariant {α : Place E → Fin r → ℂ} {β : Multiset ℂ} {g : ℂ → ℂ} (h : IsLocal v α β g) {Ψ : Mv r v → ℂ} (hΨ : IsStep Ψ) {m : ℕ}
    (h1 : ∀ y, ft Ψ y ≠ 0 → ∃ k, (k ∈ maximalCompact r v ∧ matrixAt v k ∈ Spectrum.principal r m E) ∧ k.1 = of y)
    (h2 : ∫ k, ft Ψ (of.symm k.1) ∂muAt r v = 1) {f : GA r E → ℂ} (hf : InClass α f)
    (hm : ∀ κ ∈ Spectrum.principal r m E, ∀ g, f (g * κ) = f g) (s : ℂ) : yl β Ψ (placeNormNegPow v s) f = g (placeNormNegPow v s) • f := by
  have hz : ∀ X, zl (-1) (ft Ψ) X f = f := fun X => by
    funext x₀
    rw [zl, LocalHaarMeasure.int, ← one_mul (f x₀), ← h2, ← integral_mul_const]
    congr 1; funext k
    by_cases h0 : ft Ψ (of.symm k.1) = 0
    · simp [h0]
    obtain ⟨k', ⟨hk, hp⟩, e⟩ := h1 _ h0
    obtain rfl : k' = k := Units.ext e
    have hd := (LocalHaarMeasure.mem_K.1 hk).2
    have ho : ordAt k'.1.det = 0 := by
      have := norm_ord k'.det_ne_zero
      rw [hd, eq_comm, zpow_eq_one_iff_right₀ (pnorm_pos v).le (one_lt_pnorm' v).ne'] at this
      omega
    rw [hd, ho, _root_.zpow_neg_one, map_inv, hm _ (inv_mem hp)]; simp
  funext x₀
  have := eq_of_large (u := fun s => yl β Ψ (placeNormNegPow v (-s)) f x₀) (v := fun s => g (placeNormNegPow v (-s)) * f x₀) (by
    simp only [yl, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Differentiable.fun_sum fun e _ => ((differentiable_placeNormNegPow.comp differentiable_neg).zpow (.inl fun s => placeNormNegPow_apply_ne_zero _)).mul_const _)
    (((diff_g h).comp differentiable_neg).mul_const _) (σ := r) fun s hs => by
      rw [h.equation Ψ f _ hΨ hf, hz]; · rfl
      rw [placeNormNegPow, neg_neg, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast pnorm_pos v), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_pnorm' v).le hs.le
  simpa using congrFun this (-s)

theorem average {G : GA r E → ℝ≥0∞} (hG : Measurable G) (hK : ∀ k ∈ maximalCompact r v, ∀ x, G (x * matrixAt v k) = G x)
    {a : GL (Fin r) (Loc v) → ℝ≥0∞} (ha : Measurable a) (h1 : ∫⁻ k, a k ∂muAt r v ≤ 1) :
    ∫⁻ x, G x * a (comp v x) ∂.haar ≤ ∫⁻ x, G x ∂.haar := by
  have hm : MeasurableSet (maximalCompact r v : Set (GL (Fin r) (Loc v))) := by
    rw [← LocalHaarMeasure.emb.measurableSet_image, LocalHaarMeasure.image_K]; exact LocalHaarMeasure.meas_U
  have hc : Measurable (comp v : GA r E → _) := continuous_comp.measurable
  calc _ = ∫⁻ k in maximalCompact r v, ∫⁻ x, G x * a (comp v x) ∂.haar ∂muAt r v := by rw [setLIntegral_const, LocalHaarMeasure.one, mul_one]
    _ = ∫⁻ k in maximalCompact r v, ∫⁻ x, G x * a (comp v x * k) ∂.haar ∂muAt r v := setLIntegral_congr_fun hm fun k hk => by
      rw [← lintegral_mul_right_eq_self _ (matrixAt v k)]
      simp only [hK k hk, map_mul, comp_matrixAt]
    _ ≤ ∫⁻ k, ∫⁻ x, G x * a (comp v x * k) ∂.haar ∂muAt r v := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ∫⁻ k, G x * a (comp v x * k) ∂muAt r v ∂.haar :=
      lintegral_lintegral_swap ((hG.comp measurable_snd).mul (ha.comp ((hc.comp measurable_snd).mul measurable_fst))).aemeasurable
    _ ≤ _ := lintegral_mono fun x => by
      rw [lintegral_const_mul (f := fun k => a (comp v x * k)) _ (ha.comp (measurable_const_mul _)), lintegral_mul_left_eq_self a]
      exact mul_le_of_le_one_right' h1

theorem average_prod {G : GA r E → ℝ≥0∞} (hG : Measurable G) (hK : ∀ v, ∀ k ∈ maximalCompact r v, ∀ x, G (x * matrixAt v k) = G x)
    {a : ∀ v : Place E, GL (Fin r) (Loc v) → ℝ≥0∞} (ha : ∀ v, Measurable (a v)) (h1 : ∀ v, ∫⁻ k, a v k ∂muAt r v ≤ 1) (T : Finset (Place E)) :
    ∫⁻ x, G x * ∏ v ∈ T, a v (comp v x) ∂.haar ≤ ∫⁻ x, G x ∂.haar := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    refine le_trans ?_ ih
    simp only [Finset.prod_insert hv, mul_comm (a v _), ← mul_assoc]
    refine average (G := fun x => G x * ∏ w ∈ T, a w (comp w x)) (hG.mul (Finset.measurable_prod _ fun w _ => (ha w).comp continuous_comp.measurable)) (fun k hk x => ?_) (ha v) (h1 v)
    rw [hK v k hk, Finset.prod_congr rfl fun w hw => by rw [map_mul, comp_matrixAt_ne (fun h : w = v => hv (h ▸ hw)), mul_one]]

end BoundAtInfinity
end GeneralLinearForms.Arcs

import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.FactoredVectorLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.IntegrandBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.Fubini

open Filter Complex RamanujanSelberg Matrix MeasureTheory Metric
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitarityDiagonalMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.ParameterTestIntegral
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem lastRow_apply (hn : 0 < n) (g : GL (Fin n) 𝕜) (b : Fin n) : ArchimedeanWhittaker.lastRow₃ g b = g.val ⟨n - 1, by omega⟩ b := by
  unfold ArchimedeanWhittaker.lastRow₃
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [if_pos (by show n - 1 + 1 = n; omega)]
  · intro a _ ha
    rw [if_neg]; intro e; exact ha (Fin.ext (by show a.val = n - 1; omega))
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lastRow_unipotent_mul₆ (hn : 0 < n) (y g : GL (Fin n) 𝕜) (hy : Uni y) : ArchimedeanWhittaker.lastRow₃ (y * g) = ArchimedeanWhittaker.lastRow₃ g := by
  funext b
  rw [lastRow_apply hn, lastRow_apply hn, Units.val_mul, mul_apply, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [hy _ _ le_rfl, if_pos rfl, one_mul]
  · intro a _ ha
    have hle : a ≤ (⟨n - 1, by omega⟩ : Fin n) := by rw [Fin.le_def]; have := a.isLt; show a.val ≤ n - 1; omega
    rw [hy _ _ hle, if_neg (Ne.symm ha), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lastRow_scalar_mul (hn : 0 < n) (z : 𝕜ˣ) (g : GL (Fin n) 𝕜) : ArchimedeanWhittaker.lastRow₃ (blockScalarDiagonal n z * g) = (z : 𝕜) • ArchimedeanWhittaker.lastRow₃ g := by
  funext b
  rw [lastRow_apply hn, Pi.smul_apply, lastRow_apply hn, Units.val_mul]
  show ((diagonal fun a : Fin n => if a.val < n then (z : 𝕜) else 1) * g.val) _ b = _
  rw [diagonal_mul, if_pos (by show n - 1 < n; omega), smul_eq_mul]

theorem lastRow_ne_zero₂ (hn : 0 < n) (g : GL (Fin n) 𝕜) : ArchimedeanWhittaker.lastRow₃ g ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun g.val_inv ⟨n - 1, by omega⟩) ⟨n - 1, by omega⟩
  rw [mul_apply, one_apply_eq] at h1
  have : ∀ b, g.val ⟨n - 1, by omega⟩ b = 0 := fun b => by rw [← lastRow_apply hn, h]; rfl
  simp [this] at h1

theorem continuous_lastRow_gl : Continuous (ArchimedeanWhittaker.lastRow₃ : GL (Fin n) 𝕜 → Fin n → 𝕜) := by
  refine continuous_pi fun b => ?_
  unfold ArchimedeanWhittaker.lastRow₃
  refine continuous_finset_sum _ fun a _ => ?_
  split_ifs
  · exact cont_val a b
  · exact continuous_const

def diagonalMatrixFun (t : Fin n → 𝕜) : Mx n 𝕜 := fun a b => if a = b then t a else 0

theorem isUnit_dM_and_uf_eq_dg (t : Fin n → 𝕜) (h : ∀ i, t i ≠ 0) : IsUnit (of (diagonalMatrixFun t) : Matrix (Fin n) (Fin n) 𝕜) ∧ GeneralLinearForms.Proofs₂.L_j35.uf (diagonalMatrixFun t) = dg fun i => Units.mk0 _ (h i) := by
  have e : (dg fun i => Units.mk0 _ (h i) : GL (Fin n) 𝕜).val = of (diagonalMatrixFun t) := by
    ext a b
    show (diagonal fun i => t i) a b = if a = b then t a else 0
    rw [diagonal_apply]
  have hu : IsUnit (of (diagonalMatrixFun t) : Matrix (Fin n) (Fin n) 𝕜) := ⟨_, e⟩
  refine ⟨hu, ?_⟩
  unfold GeneralLinearForms.Proofs₂.L_j35.uf
  rw [dif_pos hu]
  exact Units.ext (hu.unit_spec.trans e.symm)

theorem continuous_dM₂ : Continuous (diagonalMatrixFun : (Fin n → 𝕜) → Mx n 𝕜) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  unfold diagonalMatrixFun
  split_ifs
  · exact continuous_apply a
  · exact continuous_const

theorem mp_norm (t : 𝕜) (s : ℂ) : ‖mp t s‖ = Real.exp (s.re * Real.log (md t)) := by
  unfold mp; rw [Complex.norm_exp]; simp

theorem main : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → WhittakerSquareIntegralPositive := by
  intro hiw 𝕜 _ _ _ μ hμ n ν hν W Φ x hn hW hWu hWz ⟨g₀, hg₀⟩ hΦ hΦ1 hΦ0
  haveI : μ.IsAddHaarMeasure := hμ
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨hK, _, hUK, hdec, _⟩ := hiw 𝕜 n
  have hl0 : 0 < ‖ArchimedeanWhittaker.lastRow₃ g₀‖ := norm_pos_iff.2 (lastRow_ne_zero₂ hn g₀)
  let z : 𝕜ˣ := Units.mk0 ((‖ArchimedeanWhittaker.lastRow₃ g₀‖⁻¹ : ℝ) : 𝕜) (by exact_mod_cast (inv_pos.2 hl0).ne')
  let g₁ := blockScalarDiagonal n z * g₀
  have hg₁ : ‖ArchimedeanWhittaker.lastRow₃ g₁‖ = 1 := by
    show ‖ArchimedeanWhittaker.lastRow₃ (blockScalarDiagonal n z * g₀)‖ = 1
    rw [lastRow_scalar_mul hn, norm_smul]
    show ‖((‖ArchimedeanWhittaker.lastRow₃ g₀‖⁻¹ : ℝ) : 𝕜)‖ * _ = 1
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hl0), inv_mul_cancel₀ hl0.ne']
  obtain ⟨y, t, o₀, hy, ho₀, hdc, _⟩ := hdec g₁ (bn g₁) (fun a b => by
    have nn : ∀ a b, 0 ≤ ‖g₁.val a b‖ + ‖g₁.inv a b‖ := fun a b => by positivity
    have t1 : ‖g₁.val a b‖ + ‖g₁.inv a b‖ ≤ ∑ a, ∑ b, (‖g₁.val a b‖ + ‖g₁.inv a b‖) :=
      le_trans (Finset.single_le_sum (f := fun b => ‖g₁.val a b‖ + ‖g₁.inv a b‖) (fun j _ => nn a j) (Finset.mem_univ b))
        (Finset.single_le_sum (f := fun a => ∑ b, (‖g₁.val a b‖ + ‖g₁.inv a b‖)) (fun i _ => Finset.sum_nonneg fun j _ => nn i j) (Finset.mem_univ a))
    unfold bn
    constructor <;> nlinarith [norm_nonneg (g₁.val a b), norm_nonneg (g₁.inv a b)])
  let t₀ : Fin n → 𝕜 := fun i => (t i).val
  have ht₀ : ∀ i, t₀ i ≠ 0 := fun i => (t i).ne_zero
  have hpt : dg t * o₀ = GeneralLinearForms.Proofs₂.L_j35.uf (diagonalMatrixFun t₀) * o₀ := by
    rw [(isUnit_dM_and_uf_eq_dg t₀ ht₀).2]; congr 2
    funext i; exact Units.ext rfl
  let G : GL (Fin n) 𝕜 → ℝ := fun g => ‖W g‖ ^ 2 * Φ (ArchimedeanWhittaker.lastRow₃ g) * Real.exp (x * Real.log (md g.val.det))
  let jt : GL (Fin n) 𝕜 × (Fin n → 𝕜) → ℝ := fun p => G (GeneralLinearForms.Proofs₂.L_j35.uf (diagonalMatrixFun p.2) * p.1) * ∏ i : Fin n, Real.exp ((2 * (i.val : ℝ) - n) * Real.log (md (p.2 i)))
  have hdetc : Continuous fun g : GL (Fin n) 𝕜 => g.val.det := (Units.continuous_val : Continuous fun g : GL (Fin n) 𝕜 => g.val).matrix_det
  have hmdc : ∀ u : 𝕜, u ≠ 0 → ContinuousAt (fun u : 𝕜 => Real.log (md u)) u := fun u hu =>
    (Real.continuousAt_log (md_pos hu).ne').comp modulus_continuous₂.continuousAt
  have hG : Continuous G := by
    refine ((hW.norm.pow 2).mul (hΦ.comp continuous_lastRow_gl)).mul (Real.continuous_exp.comp (continuous_const.mul ?_))
    refine continuous_iff_continuousAt.2 fun g => ?_
    exact ContinuousAt.comp (x := g) (g := fun u : 𝕜 => Real.log (md u)) (f := fun g : GL (Fin n) 𝕜 => g.val.det) (hmdc _ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero) hdetc.continuousAt
  have hjc : ContinuousAt jt (o₀, t₀) := by
    refine ContinuousAt.mul ?_ ?_
    · refine hG.continuousAt.comp (ContinuousAt.mul ?_ continuousAt_fst)
      exact ContinuousAt.comp (x := ((o₀, t₀) : GL (Fin n) 𝕜 × (Fin n → 𝕜))) (g := GeneralLinearForms.Proofs₂.L_j35.uf) (f := fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) => diagonalMatrixFun p.2) (GeneralLinearForms.Proofs₂.L_j35.continuousAt_toUnit (diagonalMatrixFun t₀) (isUnit_dM_and_uf_eq_dg t₀ ht₀).1) (continuous_dM₂.comp continuous_snd).continuousAt
    · refine tendsto_finset_prod _ fun i _ => ?_
      refine Real.continuous_exp.continuousAt.comp (continuousAt_const.mul ?_)
      exact ContinuousAt.comp (x := ((o₀, t₀) : GL (Fin n) 𝕜 × (Fin n → 𝕜))) (g := fun u : 𝕜 => Real.log (md u)) (f := fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) => p.2 i) (hmdc _ (ht₀ i)) ((continuous_apply i).comp continuous_snd).continuousAt
  have hj0 : 0 < jt (o₀, t₀) := by
    refine mul_pos (mul_pos (mul_pos ?_ ?_) (Real.exp_pos _)) (Finset.prod_pos fun i _ => Real.exp_pos _)
    · have : ‖W (GeneralLinearForms.Proofs₂.L_j35.uf (diagonalMatrixFun t₀) * o₀)‖ = ‖W g₀‖ := by
        rw [← hpt, ← hWz z g₀, ← hWu y (dg t * o₀) hy, ← mul_assoc, ← hdc]
      show 0 < ‖W (GeneralLinearForms.Proofs₂.L_j35.uf (diagonalMatrixFun t₀) * o₀)‖ ^ 2
      rw [this]; exact pow_pos (norm_pos_iff.2 hg₀) 2
    · have : ArchimedeanWhittaker.lastRow₃ (GeneralLinearForms.Proofs₂.L_j35.uf (diagonalMatrixFun t₀) * o₀) = ArchimedeanWhittaker.lastRow₃ g₁ := by
        rw [← hpt, hdc, mul_assoc, lastRow_unipotent_mul₆ hn _ _ hy]
      show 0 < Φ (ArchimedeanWhittaker.lastRow₃ (GeneralLinearForms.Proofs₂.L_j35.uf (diagonalMatrixFun t₀) * o₀))
      rw [this]
      exact lt_of_lt_of_le one_pos (hΦ1 _ hg₁.ge (by rw [hg₁]; norm_num))
  have hU : {p : GL (Fin n) 𝕜 × (Fin n → 𝕜) | ∀ i, p.2 i ≠ 0} ∈ 𝓝 (o₀, t₀) := by
    have : IsOpen {p : GL (Fin n) 𝕜 × (Fin n → 𝕜) | ∀ i, p.2 i ≠ 0} := by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_ne_fun ((continuous_apply i).comp continuous_snd) continuous_const
    exact this.mem_nhds ht₀
  have hN := Filter.inter_mem (hjc.eventually (lt_mem_nhds (half_lt_self hj0))) hU
  obtain ⟨V, hV, T', hT', hsub⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨V₀, hV₀, hVo, hVm⟩ := _root_.mem_nhds_iff.1 hV
  obtain ⟨T₀, hT₀, hTo, hTm⟩ := _root_.mem_nhds_iff.1 hT'
  have hνV : 0 < ν V₀ := by
    have hc : Continuous fun u : GL (Fin n) 𝕜 => u * o₀ := continuous_id.mul continuous_const
    have h1 : (fun u : GL (Fin n) 𝕜 => u * o₀) ⁻¹' V₀ ∈ 𝓝 (1 : GL (Fin n) 𝕜) := (hVo.preimage hc).mem_nhds (by simpa using hVm)
    have h2 := nu_pos hν hK (fun o ho => (hUK o ho).2.2.1) h1
    rwa [← Measure.map_apply hc.measurable hVo.measurableSet, (hν.2.2 o₀ ho₀).2] at h2
  have hπT : 0 < (Measure.pi fun _ : Fin n => μ) T₀ := hTo.measure_pos _ ⟨t₀, hTm⟩
  have hle : ∀ p ∈ V₀ ×ˢ T₀, ENNReal.ofReal (jt (o₀, t₀) / 2) ≤ ‖inI (fun g => ((‖W g‖ ^ 2 * Φ (ArchimedeanWhittaker.lastRow₃ g) : ℝ) : ℂ) * mp g.val.det x) p.1 p.2‖ₑ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hsub (⟨hV₀ hp.1, hT₀ hp.2⟩ : p ∈ V ×ˢ T')
    have h1' : jt (o₀, t₀) / 2 < jt p := h1
    have h2 : ∀ i, p.2 i ≠ 0 := h2
    have e : ‖inI (fun g => ((‖W g‖ ^ 2 * Φ (ArchimedeanWhittaker.lastRow₃ g) : ℝ) : ℂ) * mp g.val.det x) p.1 p.2‖ = jt p := by
      unfold inI
      rw [dif_pos h2, norm_mul, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (hΦ0 _)), mp_norm, ← (isUnit_dM_and_uf_eq_dg p.2 h2).2]
      have eP : ∏ i : Fin n, ‖mp (p.2 i) (2 * (i.val : ℂ) - n)‖ = ∏ i : Fin n, Real.exp ((2 * (i.val : ℝ) - n) * Real.log (md (p.2 i))) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mp_norm]; simp
      rw [eP, Complex.ofReal_re]
    rw [← ofReal_norm_eq_enorm, e]
    exact ENNReal.ofReal_le_ofReal h1'.le
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (jt (o₀, t₀) / 2) * (ν.prod (Measure.pi fun _ : Fin n => μ)) (V₀ ×ˢ T₀) := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (half_pos hj0)).ne' (ENNReal.mul_pos hνV.ne' hπT.ne').ne'
    _ = ∫⁻ p in V₀ ×ˢ T₀, ENNReal.ofReal (jt (o₀, t₀) / 2) ∂(ν.prod (Measure.pi fun _ : Fin n => μ)) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ p in V₀ ×ˢ T₀, ‖inI (fun g => ((‖W g‖ ^ 2 * Φ (ArchimedeanWhittaker.lastRow₃ g) : ℝ) : ℂ) * mp g.val.det x) p.1 p.2‖ₑ ∂(ν.prod (Measure.pi fun _ : Fin n => μ)) :=
        setLIntegral_mono' (hVo.prod hTo).measurableSet hle
    _ ≤ _ := setLIntegral_le_lintegral _ _

end GeneralLinearForms.Proofs₂.UnitarityDiagonalMatrices

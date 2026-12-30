import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UniformBounds.ParameterDeformation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformStripBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.UniformVerticalStripBound GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison

theorem main : ArchimedeanWhittaker.St_wf → JacquetFunctionals.St_flat → JacquetFunctionals.ExponentListShiftRules → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → PrincipalSeriesWeakEquation₂ → St_P5 → GammaIdentityUniformInShifts → ZetaIntegralsHolomorphicInFamily → SmallExponentBlockContinuation → St_cau → LineIntegralHolomorphicInParameter → ReciprocalGammaGrowthInStrips → St_ub1 := by
  intro hwf hflat _ heb hggI hP5 hgamc hzfh hubU hcau hkch hrgb μ hμ r ν hν L hL f₀ hf₀ X hX p hp1 hp2 f hf hU1 hU2
  have hW' : IsWhittakerTypeWithGauges (-1) (Wf μ (-1) X f) := (hwf ℝ μ r (-1) hμ (by simp) X).1 f hf
  obtain ⟨δ, hδ, HU⟩ := hubU μ hμ r ν hν X p hX f hf hU1 hU2
  obtain ⟨u, -, Hu⟩ := hgamc L X p hp1 hp2
  set v := vv' δ L with hvd
  have hv : v.length = L.length := length_deformed_parameters δ L
  obtain ⟨F, hHS, hF0, hFm, -⟩ := hflat ℝ (r + 1) (bL L) (v2 v) f₀ hf₀
  have hlist : ∀ z : ℂ, auxiliaryItem₄ (bL L) (z • (v2 v : Fin (r + 1) → ℂ)) = bL (ShiftedAlongLine L v z) := fun z => (pairBlockList_shift L v z hv hL.symm).symm
  obtain ⟨σz, Z1, Z2, Z3⟩ := hzfh ℝ μ hμ (r + 1) r (Nat.lt_succ_self r) ν hν (bL L) (v2 v) F _ 2 hHS hFm hW'
  simp only [hlist] at Z1 Z2 Z3 hFm
  set W' := Wf μ (-1) X f with hWd'
  set sg := characterSignPow ℝ (r + 1) X with hsg
  let zeF : ℂ → ℂ → ℂ := fun z w => ze μ ν r.le_succ (Wf μ 1 (bL (ShiftedAlongLine L v z)) (F z)) W' w
  let zdF : ℂ → ℂ → ℂ := fun z w => zd μ ν (Wf μ 1 (bL (ShiftedAlongLine L v z)) (F z)) W' w
  let eL : ℂ → ℂ → ℂ := fun z w => ((ShiftedAlongLine L v z).map (ΘEL X w)).prod
  let eR : ℂ → ℂ → ℂ := fun z w => ((ShiftedAlongLine L v z).map (ΘER X w)).prod
  let rG : ℂ → ℂ → ℂ := fun z w => ((ShiftedAlongLine L v z).map (Θrg p w)).prod
  let rD : ℂ → ℂ → ℂ := fun z w => ((ShiftedAlongLine L v z).map (Θrd p w)).prod
  have fEL := family_leftFactor heb X
  have fER := family_rightFactor heb X
  have frg := family_reciprocalGamma hrgb p
  have frd := family_dualReciprocalGamma hrgb p
  have key : ∀ z, z ∈ Metric.ball (0 : ℂ) 2 → ∃ Hz : ℂ → ℂ, IsEntireBoundedInStrips Hz ∧ (∀ w : ℂ, σz < w.re → Hz w = zeF z w * eL z w) ∧ ∀ w : ℂ, w.re < -σz → Hz w = zdF z w * sg * eR z w := by
    intro z hz
    have hl : (bL (ShiftedAlongLine L v z)).length = r + 1 := by rw [GeneralLinearForms.Proofs₂.BlockListTorusBound.length_pairBlockList, length_Lz L v z hv]; exact hL
    have hWz : IsWhittakerTypeWithGauges 1 (Wf μ 1 (bL (ShiftedAlongLine L v z)) (F z)) := (hwf ℝ μ (r + 1) 1 hμ one_ne_zero _).1 (F z) (hFm z)
    have hGG := (hggI ℝ μ hμ (r + 1) _ hl (F z) (hFm z)).2 1 one_ne_zero
    obtain ⟨Hz, σ₀, hBS, hP⟩ := hP5 ℝ μ hμ (r + 1) r (Nat.lt_succ_self r) ν hν _ X _ hl hX hWz hGG f hf
    refine ⟨Hz, hBS, ?_, ?_⟩
    · exact idR Hz _ σz σ₀ hBS.1.differentiableOn ((Z2 z hz).1.mul (differentiable_prod_map_family fEL _).differentiableOn) (fun w hw => by
        rw [← (hP w hw).2.1, EL_tensor_eq_prod₂])
    · refine idL Hz _ (-σz) (-σ₀) hBS.1.differentiableOn (((Z2 z hz).2.mul_const sg).mul (differentiable_prod_map_family fER _).differentiableOn) (fun w hw => ?_)
      have := (hP (-w) (by rw [neg_re]; linarith)).2.2.2.2
      rw [neg_neg] at this
      rw [← this, ER_tensor_eq_prod₂]
  choose! H hH using key
  refine ⟨max σz 0, fun b hb => ?_⟩
  have hbz : σz < b := lt_of_le_of_lt (le_max_left _ _) hb
  have hb0 : 0 < b := lt_of_le_of_lt (le_max_right _ _) hb
  have reb : ∀ y : ℝ, ((b : ℂ) + y * I).re = b := fun y => by simp
  have renb : ∀ y : ℝ, (((-b : ℝ) : ℂ) + y * I).re = -b := fun y => by simp
  obtain ⟨Cz, hCz⟩ := Z3 b b hbz
  have zeOK : ExpBoundedOnVerticalLine zeF b :=
    { ct := fun z hz => (Z2 z hz).1.continuousOn.comp_continuous (by fun_prop) fun y => by show σz < _; rw [reb]; exact hbz
      dz := fun y => (Z1 _ (by rw [reb]; exact hbz)).1
      bd := ⟨Cz, 0, fun z hz y => by simpa using (hCz z hz _ (reb y).ge (reb y).le).1⟩ }
  have zdOK : ExpBoundedOnVerticalLine zdF (-b) :=
    { ct := fun z hz => (Z2 z hz).2.continuousOn.comp_continuous (by fun_prop) fun y => by show _ < -σz; rw [renb]; linarith
      dz := fun y => by
        have := (Z1 (-(((-b : ℝ) : ℂ) + y * I)) (by rw [neg_re, renb]; linarith)).2
        simpa only [neg_neg] using this
      bd := ⟨Cz, 0, fun z hz y => by
        have := (hCz z hz (-(((-b : ℝ) : ℂ) + y * I)) (by rw [neg_re, renb]; linarith) (by rw [neg_re, renb]; linarith)).2
        simpa only [neg_neg, zero_mul, Real.exp_zero, mul_one] using this⟩ }
  have oAR : ExpBoundedOnVerticalLine (fun z w => zeF z w * rG z w) b := zeOK.mul (expBoundedOnVerticalLine_prod_Lz frg L v b)
  have oAL : ExpBoundedOnVerticalLine (fun z w => zdF z w * sg * u * rD z w) (-b) := ((zdOK.expBounded_mul_const sg).expBounded_mul_const u).mul (expBoundedOnVerticalLine_prod_Lz frd L v (-b))
  have oBR : ExpBoundedOnVerticalLine (fun z w => zeF z w * eL z w) b := zeOK.mul (expBoundedOnVerticalLine_prod_Lz fEL L v b)
  have oBL : ExpBoundedOnVerticalLine (fun z w => zdF z w * sg * eR z w) (-b) := (zdOK.expBounded_mul_const sg).mul (expBoundedOnVerticalLine_prod_Lz fER L v (-b))
  have m1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simp
  have m0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simp
  have hE : ∀ᶠ z in 𝓝 (1 : ℂ), ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ a' b' : ℝ, ∃ C c : ℝ, ∀ s : ℂ, a' ≤ s.re → s.re ≤ b' → ‖E s‖ ≤ C * Real.exp (c * |s.im|)) ∧
      (∀ y : ℝ, E ((b : ℂ) + y * I) = zeF z ((b : ℂ) + y * I) * rG z ((b : ℂ) + y * I)) ∧
      (∀ y : ℝ, E (((-b : ℝ) : ℂ) + y * I) = zdF z (((-b : ℝ) : ℂ) + y * I) * sg * u * rD z (((-b : ℝ) : ℂ) + y * I)) ∧ ∀ w, E w * eL z w = H z w * rG z w := by
    filter_upwards [eventually_nhds_one_re_lt_and_pairwise δ hδ L, Metric.isOpen_ball.mem_nhds m1] with z hz hzb
    obtain ⟨E, σ', dE, gE, hEq⟩ := HU (ShiftedAlongLine L v z) u (by rw [length_Lz L v z hv]; exact hL) hz.1 hz.2 (fun s => Hu v z s hv) (F z) (hFm z)
    have eR' : ∀ w : ℂ, σz < w.re → E w = zeF z w * rG z w :=
      idR E _ σz σ' dE.differentiableOn ((Z2 z hzb).1.mul (differentiable_prod_map_family frg _).differentiableOn) (fun w hw => by rw [← (hEq w hw).1, rg_tensor_eq_prod])
    have eL' : ∀ w : ℂ, w.re < -σz → E w = zdF z w * sg * u * rD z w := by
      refine idL E _ (-σz) (-σ') dE.differentiableOn ((((Z2 z hzb).2.mul_const sg).mul_const u).mul (differentiable_prod_map_family frd _).differentiableOn) (fun w hw => ?_)
      have := (hEq (-w) (by rw [neg_re]; linarith)).2
      rw [neg_neg] at this
      rw [← this]
      have e : (1 : ℂ) + -w = 1 - w := by ring
      rw [e, rg_dualParameter_eq_prod]
    refine ⟨E, dE, gE, fun y => eR' _ (by rw [reb]; exact hbz), fun y => eL' _ (by rw [renb]; linarith), fun w => ?_⟩
    exact idR (fun w => E w * eL z w) (fun w => H z w * rG z w) (w.re - 1) σz (dE.mul (differentiable_prod_map_family fEL _)).differentiableOn (((hH z hzb).1.1).mul (differentiable_prod_map_family frg _)).differentiableOn
      (fun w' hw' => by
        show E w' * eL z w' = H z w' * rG z w'
        rw [eR' w' hw', (hH z hzb).2.1 w' hw']; ring) w (by linarith)
  have CR := carry hcau hkch b hb0 _ _ _ _ eL rG H oAR oAL oBR oBL (fun w => differentiable_prod_map_deform fEL w L v) (fun w => differentiable_prod_map_deform frg w L v)
    (fun z hz => ⟨(hH z hz).1, fun y => (hH z hz).2.1 _ (by rw [reb]; exact hbz), fun y => (hH z hz).2.2 _ (by rw [renb]; linarith)⟩) hE
  obtain ⟨C1, c1, b1⟩ := oAR.bd
  obtain ⟨C2, c2, b2⟩ := oAL.bd
  obtain ⟨dK1, gK1⟩ := (hkch (fun z w => zeF z w * rG z w) b C1 c1 2 oAR.ct oAR.dz b1).2 0 m0
  obtain ⟨dK2, gK2⟩ := (hkch (fun z w => zdF z w * sg * u * rD z w) (-b) C2 c2 2 oAL.ct oAL.dz b2).2 0 m0
  have hL0 : ShiftedAlongLine L v 0 = L := shiftedList_zero L v hv
  have z0 : ∀ w, zeF 0 w = ze μ ν r.le_succ (Wf μ 1 (bL L) f₀) W' w := fun w => by simp only [zeF, hL0, hF0]
  have d0 : ∀ w, zdF 0 w = zd μ ν (Wf μ 1 (bL L) f₀) W' w := fun w => by simp only [zdF, hL0, hF0]
  have el0 : ∀ w, eL 0 w = GaussianGammaProductLeft ℝ (entrySums (bL L) X) w := fun w => by rw [EL_tensor_eq_prod₂]; simp only [eL, hL0]
  have er0 : ∀ w, eR 0 w = GaussianGammaProductRight ℝ (entrySums (bL L) X) w := fun w => by rw [ER_tensor_eq_prod₂]; simp only [eR, hL0]
  have rg0 : ∀ w, rG 0 w = rg (lR (tR L p)) w := fun w => by rw [rg_tensor_eq_prod]; simp only [rG, hL0]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  set K1 : ℂ → ℂ := ArchimedeanRankinSelberg.GaussianCauchyIntegral (fun w => zeF 0 w * rG 0 w) b with hK1
  set K2 : ℂ → ℂ := ArchimedeanRankinSelberg.GaussianCauchyIntegral (fun w => zdF 0 w * sg * u * rD 0 w) (-b) with hK2
  have hS1 : {s : ℂ | -b < s.re ∧ s.re < b} ⊆ {s : ℂ | s.re ≠ b} := fun s hs => hs.2.ne
  have hS2 : {s : ℂ | -b < s.re ∧ s.re < b} ⊆ {s : ℂ | s.re ≠ -b} := fun s hs => hs.1.ne'
  have dEf : DifferentiableOn ℂ (fun s => (2 * Real.pi : ℂ)⁻¹ * (K1 s - K2 s)) {s | -b < s.re ∧ s.re < b} := ((dK1.mono hS1).sub (dK2.mono hS2)).const_mul _
  have rel : ∀ s : ℂ, -b < s.re → s.re < b → (2 * Real.pi : ℂ)⁻¹ * (K1 s - K2 s) * eL 0 s = H 0 s * rG 0 s := by
    intro s h1 h2
    have := CR s h1 h2
    field_simp
    linear_combination this
  refine ⟨fun s => (2 * Real.pi : ℂ)⁻¹ * (K1 s - K2 s), dEf, fun δ' hδ' => ?_, fun s hs1 hs2 => ⟨?_, ?_⟩⟩
  · set δ'' : ℝ := min δ' (1 / (2 * b)) with hδ''
    have hd0 : 0 < δ'' := lt_min hδ' (by positivity)
    have hd1 : δ'' ≤ δ' := min_le_left _ _
    have hd2 : 2 * b ≤ δ''⁻¹ := by
      have : δ'' ≤ 1 / (2 * b) := min_le_right _ _
      rw [le_inv_comm₀ (by positivity) hd0]; simpa using this
    obtain ⟨G1, hG1⟩ := gK1 δ'' hd0
    obtain ⟨G2, hG2⟩ := gK2 δ'' hd0
    refine ⟨‖(2 * Real.pi : ℂ)⁻¹‖ * (|G1| + |G2|), max c1 c2, fun s h1 h2 => ?_⟩
    have a1 : |s.re - b| = b - s.re := by rw [abs_of_nonpos (by linarith)]; ring
    have a2 : |s.re - -b| = s.re + b := by rw [abs_of_nonneg (by linarith)]; ring
    have e1 := hG1 s (by rw [a1]; linarith) (by rw [a1]; linarith)
    have e2 := hG2 s (by rw [a2]; linarith) (by rw [a2]; linarith)
    have x1 : Real.exp (c1 * |s.im|) ≤ Real.exp (max c1 c2 * |s.im|) := Real.exp_le_exp.mpr (by gcongr; exact le_max_left _ _)
    have x2 : Real.exp (c2 * |s.im|) ≤ Real.exp (max c1 c2 * |s.im|) := Real.exp_le_exp.mpr (by gcongr; exact le_max_right _ _)
    have f1 : ‖K1 s‖ ≤ |G1| * Real.exp (max c1 c2 * |s.im|) := le_trans e1 (by
      calc G1 * Real.exp (c1 * |s.im|) ≤ |G1| * Real.exp (c1 * |s.im|) := by gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr)
    have f2 : ‖K2 s‖ ≤ |G2| * Real.exp (max c1 c2 * |s.im|) := le_trans e2 (by
      calc G2 * Real.exp (c2 * |s.im|) ≤ |G2| * Real.exp (c2 * |s.im|) := by gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr)
    rw [norm_mul]
    calc _ ≤ ‖(2 * Real.pi : ℂ)⁻¹‖ * (‖K1 s‖ + ‖K2 s‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖(2 * Real.pi : ℂ)⁻¹‖ * (|G1| * Real.exp (max c1 c2 * |s.im|) + |G2| * Real.exp (max c1 c2 * |s.im|)) := by gcongr
      _ = _ := by ring
  · have hsz : σz < s.re := lt_of_le_of_lt (le_max_left _ _) hs1
    have hO : IsOpen {w : ℂ | σz < w.re ∧ -b < w.re ∧ w.re < b} := (hpR σz).inter ((hpR (-b)).inter (hpL b))
    have hc : ContinuousOn (fun w => (2 * Real.pi : ℂ)⁻¹ * (K1 w - K2 w) - zeF 0 w * rG 0 w) {w : ℂ | σz < w.re ∧ -b < w.re ∧ w.re < b} :=
      (dEf.continuousOn.mono fun w hw => hw.2).sub ((((Z2 0 m0).1.continuousOn).mono fun w hw => hw.1).mul (differentiable_prod_map_family frg _).continuous.continuousOn)
    have hZ : HasCountableZeros (eL 0) := by
      have : eL 0 = GaussianGammaProductLeft ℝ (entrySums (bL L) X) := funext el0
      rw [this]; exact countable_zeros_leftFactor_real _
    have := cancelOn _ hO _ (eL 0) hc hZ (fun w hw => by
      have r1 := rel w hw.2.1 hw.2.2
      have r2 := (hH 0 m0).2.1 w hw.1
      show ((2 * Real.pi : ℂ)⁻¹ * (K1 w - K2 w) - zeF 0 w * rG 0 w) * eL 0 w = 0
      rw [r2] at r1
      linear_combination r1) s ⟨hsz, by have := lt_of_le_of_lt (le_max_right σz 0) hs1; linarith, hs2⟩
    have h3 : (2 * Real.pi : ℂ)⁻¹ * (K1 s - K2 s) = zeF 0 s * rG 0 s := sub_eq_zero.mp this
    show _ = (2 * Real.pi : ℂ)⁻¹ * (K1 s - K2 s)
    rw [h3, z0, rg0]
  · have hsz : σz < s.re := lt_of_le_of_lt (le_max_left _ _) hs1
    have hs0 : 0 < s.re := lt_of_le_of_lt (le_max_right _ _) hs1
    have r1 := rel (-s) (by rw [neg_re]; linarith) (by rw [neg_re]; linarith)
    have r2 := (hH 0 m0).2.2 (-s) (by rw [neg_re]; linarith)
    show _ = (2 * Real.pi : ℂ)⁻¹ * (K1 (-s) - K2 (-s)) * _
    rw [← el0, r1, r2, d0, er0, rg0]

end GeneralLinearForms.Proofs₂.UniformStripBound

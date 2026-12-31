import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.SchwartzBruhatVanishing
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.BallIndicators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelPoissonSummation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.GodementJacquetMeasurability GeneralLinearForms.Proofs₂.GodementJacquetConvergence GeneralLinearForms.Proofs₂.PoissonZetaStripBound GeneralLinearForms.Proofs₂.SingularMatrixZetaIntegral
open GeneralLinearForms.ArchimedeanModels (tE RDe bT ArchimedeanZetaIntegral₃ ZIi)
open GeneralLinearForms GeneralLinearForms.FunctionalEquationLevel

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_cmp → AdelicAnalysis.St_dif → LocalZetaFunction.St_chr → LocalZetaFunction.St_ball → LocalZetaFunction.TruncatedZetaOperatorStability → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.LocalTransformsPreserveTestFunctions → LocalZetaFunction.ClassFormIsLevelVector → LocalZetaFunction.SatakeParametersUnique → LocalZetaFunction.SchwartzBruhatProductMajorant → LocalZetaFunction.SchwartzBruhatProductContinuous → LocalZetaFunction.AuxiliaryIntegralProperty → LocalZetaFunction.St_pi → LocalZetaFunction.CongruenceIndicatorIsTestFunction → LocalZetaFunction.St_shift → LocalZetaFunction.TransformOfTestFunctionIsTest → GammaMultiplicativity.ZetaIntegralSeveralPlaces → ArchimedeanModels.AdelicFourierTransformOfProduct → ArchimedeanModels.ArchimedeanProductFourierTransform → ArchimedeanModels.St_bTs → ArchimedeanModels.ArchimedeanZetaFactorIntegral → ArchimedeanModels.DualArchimedeanZetaFactorIntegral → EisensteinSums.GodementJacquetContinuationNonsingular → ZetaIntegralEvaluationAnyLevel → DualZetaIntegralEvaluationAnyLevel → PoissonSummationAnyLevel := by
  intro _ hbas hln hcmp hdif hchr hball hstR hlevj hloc2 hvecC hsatU hsbM hsbC hintg hpi hik hshift hfvT hside hftC htEF hbTs hpoA hpoB hgzB hgR hgL
    k _ _ _ _ μ A hSD
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨B, hB⟩ := lnb (hbas k) (hln k) D
  refine ⟨B, fun f S M 𝒰 a μ' c P Q φ hφ hMd hCS hSat h0 hμ' hS => ?_⟩
  obtain ⟨h1, hLev, -⟩ := hCS.2 φ hφ
  have hCl : InCuspidalClass f φ := h1.resolve_left h0
  have hSl : ∀ u ∈ S, ‖pv u M.val‖ < 1 := fun u hu => (hS u hu).1
  have hSmp : ∀ u ∈ S, IsSimpleVector u M φ := fun u hu => (hS u hu).2.1
  have hGs : ∀ u ∈ S, HasScalarZetaCoefficients u (μ' u) f (c u) := fun u hu => (hS u hu).2.2.1
  have hRep : ∀ u ∈ S, Rep u f.n (c u) (P u) (Q u) := fun u hu => (hS u hu).2.2.2
  obtain ⟨g, vec0⟩ := hvecC k f φ S M hCl hMd hLev fun u hu => ⟨a u, hSat φ hφ u hu⟩
  have vec : MatrixZetaIntegrals.Vec S M a φ := ⟨vec0.bc, vec0.inv, vec0.cen, vec0.ne, vec0.lev, fun v hv => by
    rw [← hsatU k v f.n φ _ _ vec0.ne (vec0.loc v hv).1 (hSat φ hφ v hv)]; exact vec0.loc v hv⟩
  obtain ⟨c₀, hc₀, hA⟩ := hpoA k ℝ μ _ A f M 𝒰 S hSD.1 hMd hCS
  obtain ⟨c₂', -, hBB⟩ := hpoB k ℝ μ _ A f M 𝒰 S hSD hMd hCS
  obtain ⟨c₁, d, -, hdinf, hdP, hdu, hΦ⟩ := hftC k f.n D S μ' hD hμ'
  obtain ⟨c₃, -, htE⟩ := htEF k ℝ μ _ A f.n hSD.1
  obtain ⟨cs, hcs0, hsd⟩ := hside k S μ' f φ M hμ' hCl hSl hSmp
  have ht0 : ∀ u, pv u M.val ≠ 0 := fun u => (M.isUnit.map (pv u)).ne_zero
  have htp : ∀ u, 0 < ‖pv u M.val‖ := fun u => norm_pos_iff.2 (ht0 u)
  choose ρ hρ using hchr k
  obtain ⟨ω, hω, hAu⟩ := exists_unitary_centralChar_automorphic vec
  have hN0 : TranslatedInnerProduct φ φ 1 ≠ 0 := fun h => vec.ne ((hpi k f.n ω φ φ φ f.pos hω hAu hAu hAu).2.2.2.2.1 h)
  obtain ⟨Ψ₁, hΨ₁⟩ : ∃ Ψ₁ : ∀ u : Pl k, Mx f.n (u.adicCompletion k) → ℂ, Ψ₁ = fun u => TruncatedTraceCharacter₂ u f.n (ρ u / ‖pv u M.val‖) := ⟨_, rfl⟩
  have htc : ∀ u ∈ S, ∀ e, tc u (μ' u) (Ψ₁ u) φ e = c u e * TranslatedInnerProduct φ φ 1 := fun u hu => by
    have := hμ' u
    rw [hΨ₁]
    exact tcE hstR hlevj hpi u (μ' u) f φ M (c u) (ρ u) (hρ u) hCl (hGs u hu) (hSl u hu) (hSmp u hu).1 ω hω hAu
  have hFv0 : ∀ u ∈ S, ∃ c₂ : ℂ, LocalMatrixFourierTransform₂ u (μ' u) (Ψ₁ u) = fun x => c₂ * IK u (pv u M.val) x := fun u hu => by
    have := hμ' u
    obtain ⟨-, c₂, -, hc₂, -, hFb⟩ := (hloc2 k u f.n (μ' u) (pv u M.val) (ρ u) (hρ u) (ht0 u) (hSl u hu)).2
    rw [hΨ₁]
    exact ⟨c₂, fourier_eq_const_mul_congruenceIndicator u (μ' u) _ _ c₂ hFb⟩
  choose! c₂ hFv using hFv0
  have hΨTB : ∀ u ∈ S, Ψ₁ u ∈ TsF (u.adicCompletion k) f.n ∧ IsCongruenceBiInvariant u (pv u M.val) (Ψ₁ u) := fun u hu => by
    obtain ⟨hΨT, -, hΨB⟩ := hball k u f.n _ (ρ u) (pv u M.val) (ρ u / ‖pv u M.val‖) (hρ u) (hSl u hu).le (div_pos (hρ u).pos (htp u))
    rw [PsL_ball_eq_PsR] at hΨT hΨB
    rw [hΨ₁]
    have := (htp u).ne'
    exact ⟨hΨT, hΨB (le_of_eq (by field_simp))⟩
  have hIKT : ∀ u ∈ S, (IK u (pv u M.val) : Mx f.n _ → ℂ) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
    have := hμ' u
    exact (hik k u f.n (μ' u) _ (ht0 u) (hSl u hu)).1
  obtain ⟨cL, hL⟩ := hgL k f.n μ' S M a φ d c₂ f.pos vec (fun u hu => ⟨hSl u hu, hdP u hu⟩) hdinf
  obtain ⟨σs, hsh⟩ := GeneralLinearForms.Proofs₂.GodementJacquetComparison.evV S (fun u s => (Q u).eval (qs u s) ≠ 0 ∧ ∑' e : ℤ, (1 : ℂ) ^ e * qe u f.n s e * c u e = (P u).eval (qs u s) / (Q u).eval (qs u s)) fun u hu => by
    obtain ⟨σ, h⟩ := hshift k u f.n (c u) (P u) (Q u) 1 (hRep u hu) norm_one
    exact ⟨σ, fun s hs => ⟨by simpa using (h s hs).1, by simpa using (h s hs).2.2.1⟩⟩
  have hc₀' : (c₀ : ℂ) ≠ 0 := by exact_mod_cast hc₀.ne'
  have hn1 : (1 : ℝ) ≤ f.n := by exact_mod_cast f.pos
  refine ⟨c₁ * cL * c₂' / (cs * TranslatedInnerProduct φ φ 1 ^ S.card * c₀), f.n * ln d, max ((f.n : ℝ) * f.n + 2) σs, ?_, fun Ψ hΨ hF => ?_⟩
  · rw [abs_mul, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB S d hdinf hdP hdu) (Nat.cast_nonneg _)
  obtain ⟨hs1, hs2⟩ := hbTs k ℝ _ A f.n Ψ fun i => (hΨ i).2.1
  obtain ⟨hb'c, hb'd, hΦ'⟩ := hΦ _ hs1 hs2
  have hbd := rde _ hs1.continuous hs2
  have hTs : ∀ u ∈ S, Ψ₁ u ∈ TsF (u.adicCompletion k) f.n := fun u hu => (hΨTB u hu).1
  obtain ⟨hcont, hcsup, hftE⟩ := hΦ' Ψ₁ hTs
  have hTs' : ∀ u ∈ S, LocalMatrixFourierTransform₂ u (μ' u) (Ψ₁ u) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
    have := hμ' u
    exact hfvT k u f.n (μ' u) _ (hTs u hu)
  have hcont' := hsbC k f.n S (fun u => LocalMatrixFourierTransform₂ u (μ' u) (Ψ₁ u)) (tE (bT A fun i => Ψ i)) (fun u hu => (hTs' u hu).1) hb'c
  have hI : ∀ σ ≥ (f.n : ℝ) * f.n + 2, Integrable (fun y : G k f.n => AdelicProductTestFunction S Ψ₁ (bT A fun i => Ψ i) (MatrixZetaIntegrals.vec y.val) * exp (σ * lnd y)) Measure.haar ∧
      Integrable (fun y : G k f.n => ft (AdelicProductTestFunction S Ψ₁ (bT A fun i => Ψ i)) (MatrixZetaIntegrals.vec y.valᵀ) * exp (σ * lnd y)) Measure.haar := by
    intro σ hσ
    refine ⟨intg hintg hsbM _ _ _ hTs hbd hcont σ (by linarith), ?_⟩
    have h1 := (integrable_schwartzBruhat_transpose hintg hsbM _ _ _ hTs' hb'd hcont' σ (by linarith) d hdinf).const_mul (c₁ : ℂ)
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hftE]; ring
  obtain ⟨i₀⟩ : Nonempty (k →+* ℂ) := inferInstance
  have hv1 : ∀ X, (of X).det = 0 → (Ψ i₀ : GodementJacquet.Mx f.n ℝ → ℂ) X = 0 := fun X hX => by
    by_contra hne
    have := (hΨ i₀).2.2 (subset_tsupport _ hne)
    exact (Matrix.isUnit_iff_isUnit_det _).1 this |>.ne_zero hX
  obtain ⟨Z, bZ, hZ⟩ := hgzB k f.n S M a φ 1 _ ((f.n : ℝ) * f.n + 2) f.pos vec isChar_one hcont hcsup
    (fun x hx => ⟨schwartzBruhat_eq_zero_of_arch_eq_zero _ _ _ _ (van A _ i₀ hv1 x hx), by
      rw [hftE, schwartzBruhat_eq_zero_of_arch_eq_zero _ _ _ _ (by rw [pinf_comp_inv_mul_of_pinf_eq_one d hdinf, htE, van A _ i₀ (fun X hX => hF i₀ _ (det_neg_transpose_eq_zero X hX)) x hx, mul_zero]), mul_zero]⟩) hI
  refine ⟨_, boundedOnStrips_comp_add_div_const Z bZ (((f.n : ℂ) - 1) / 2) (cs * TranslatedInnerProduct φ φ 1 ^ S.card * c₀), fun s hs L L' hLp hLp' => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s + (f.n - 1) / 2 := ⟨_, rfl⟩
  have hsa : (f.n : ℝ) * f.n + 2 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hsb : σs < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have hwre : w.re = s.re + ((f.n : ℝ) - 1) / 2 := by simp [hw]
  have hw0 : (f.n : ℝ) * f.n + 2 ≤ w.re := by rw [hwre]; linarith
  have hwn : (f.n : ℝ) ≤ w.re := by nlinarith
  refine ⟨?_, ?_⟩
  · show pe S Q s * (Z (s + (f.n - 1) / 2) / (cs * TranslatedInnerProduct φ φ 1 ^ S.card * c₀)) = _
    have z1 := (hZ w hw0).1
    have hint1 : ∀ l ⊆ S, Integrable (fun y : G k f.n => (∏ u ∈ S \ l, Ψ₁ u (gv u y).val) * (AvV l f.n M).indicator (fun _ => (1 : ℂ)) y * AdelicProductTestFunction S (fun _ _ => 1) (bT A fun i => Ψ i) (MatrixZetaIntegrals.vec y.val) * exp ((w.re : ℂ) * lnd y)) Measure.haar := by
      intro l hl
      simp only [schwartzBruhat_list_aux (hbas k) S l hl M hSl Ψ₁]
      have hT2 : ∀ u ∈ S, (if u ∈ l then IK u (pv u M.val) else Ψ₁ u) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
        by_cases h : u ∈ l
        · simp only [if_pos h]; exact hIKT u hu
        · simp only [if_neg h]; exact hTs u hu
      exact intg hintg hsbM _ _ _ hT2 hbd (hΦ' _ hT2).1 w.re (by linarith)
    have h1 := hsd 1 (fun _ => 1) (fun y => AdelicProductTestFunction S (fun _ _ => 1) (bT A fun i => Ψ i) (MatrixZetaIntegrals.vec y.val)) w isChar_one (fun u _ => characterAt_trivial u)
      ((hsbC k f.n S _ _ (fun _ _ => IsLocallyConstant.const 1) hs1.continuous).comp contVec).measurable
      (fun u hu y x => (vec_mul_local_invariant hcmp u _ (schwartzBruhat_vanishing_condition u S hu _) y x).1) hwn Ψ₁ hΨTB hint1
    have hws : w - (f.n - 1) / 2 = s := by rw [hw]; ring
    simp only [MonoidHom.one_apply, mul_one] at h1 z1
    rw [hws, hgR k f.n S M a φ _ s w L f.pos vec hSl hs1.continuous hbd hsa hw hLp] at h1
    simp only [schwartzBruhat_eq_prod_mul S Ψ₁, localMatrix_vec_eq] at z1
    rw [h1] at z1
    have hQ0 : ∏ u ∈ S, (Q u).eval (qs u s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => (hsh s hsb u hu).1
    have hsum2 : ∏ u ∈ S, ∑' e : ℤ, (1 : ℂ) ^ e * qe u f.n s e * tc u (μ' u) (Ψ₁ u) φ e = (∏ u ∈ S, (P u).eval (qs u s)) / (∏ u ∈ S, (Q u).eval (qs u s)) * TranslatedInnerProduct φ φ 1 ^ S.card := by
      rw [← Finset.prod_div_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [← (hsh s hsb u hu).2, ← tsum_mul_right]
      congr 1; funext e; rw [htc u hu]; ring
    rw [hsum2, hA (fun i => Ψ i) (fun i => (Ψ i).continuous) φ hφ s w hw] at z1
    rw [← hw, z1]
    unfold pe
    field_simp
  · show Z (1 - s + (f.n - 1) / 2) / (cs * TranslatedInnerProduct φ φ 1 ^ S.card * c₀) = _
    have z2 := (hZ w hw0).2
    have e0 : (1 : ℂ) - s + (f.n - 1) / 2 = f.n - w := by rw [hw]; ring
    have h1 := hL _ s w L' hb'c hb'd hsa hw hLp'
    rw [← schwartzBruhat_congr S _ _ hFv] at h1
    rw [e0, z2]
    simp only [MonoidHom.one_apply, mul_one, hftE, mul_assoc]
    rw [integral_const_mul]
    simp only [← mul_assoc]
    rw [h1, hBB μ' Ψ φ hφ s w hw]
    push_cast
    field_simp

end GeneralLinearForms.Proofs₂.LevelPoissonSummation

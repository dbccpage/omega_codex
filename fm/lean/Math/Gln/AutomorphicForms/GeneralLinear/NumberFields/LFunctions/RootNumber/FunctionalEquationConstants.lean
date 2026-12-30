import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.SignAtInfinity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.Main.Top

section
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.GodementJacquetMeasurability GeneralLinearForms.Proofs₂.GodementJacquetConvergence GeneralLinearForms.Proofs₂.PoissonZetaStripBound GeneralLinearForms.Proofs₂.SingularMatrixZetaIntegral
open GeneralLinearForms.ArchimedeanModels (tE RDe bT ArchimedeanZetaIntegral₃ ZIi pj)
open GeneralLinearForms GeneralLinearForms.FunctionalEquationLevel
open GeneralLinearForms.Proofs₂.LevelPoissonSummation
theorem FunctionalEquationConstants.poV (hside : EpsilonFactors₂.St_side) (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (μ : Measure ℝ) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (hSD : IsSelfDualMeasure μ) (f : Form k) (S : Finset (Pl k)) M (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (a : Sys k)
    (μ' : ∀ u : Pl k, Measure (u.adicCompletion k)) (c : Pl k → ℤ → ℂ) (P Q : Pl k → ℂ[X]) (d₀ : Pl k → ℕ) (e : Pl k → ℂ) (hd : EpsilonFactors₂.Dif d₀) (hd0 : ∀ v ∉ S, d₀ v = 0) (he : ∀ v ∈ S, EpsilonFactors₂.Sgn v f (e v))
    φ (hφ : φ ∈ 𝒰) (hMd : IsModulus₂ S M) (hCS : IsClosedInvariantFormSpace f M 𝒰) (hSat : ∀ v ∈ 𝒰, ∀ u ∉ S, Sat u v (a u)) (h0 : φ ≠ 0) (hμ' : ∀ u, (μ' u).IsAddHaarMeasure)
    (hS : ∀ u ∈ S, ‖pv u M.val‖ < 1 ∧ IsSimpleVector u M φ ∧ HasScalarZetaCoefficients u (μ' u) f (c u) ∧ Rep u f.n (c u) (P u) (Q u)) :
    ∃ r σ : ℝ, 0 < r ∧ ∀ Ψ : (k →+* ℂ) → 𝓢(Mx f.n ℝ, ℂ), (∀ i, Cpt (Ψ i)) → (∀ i y, (of y).det = 0 → MatrixFourierTransform₂ μ (Ψ i) y = 0) → ∃ J : ℂ → ℂ, IsEntireBoundedInStrips J ∧ ∀ s : ℂ, σ < s.re → ∀ L L' : ℂ, LR S a 1 s L → LR S (iv a) 1 s L' →
      pe S Q s * J s = pe S P s * L * ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) (fun x => ip (fun g => φ (g * pj A x)) φ) s ∧
      J (1 - s) = r * (∏ v ∈ S, e v) * L' * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => ip (fun g => φ (g * (pj A x)⁻¹)) φ) s := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨h1, hLev, -⟩ := hCS.2 φ hφ
  have hCl : InCuspidalClass f φ := h1.resolve_left h0
  have hSl : ∀ u ∈ S, ‖pv u M.val‖ < 1 := fun u hu => (hS u hu).1
  have hSmp : ∀ u ∈ S, IsSimpleVector u M φ := fun u hu => (hS u hu).2.1
  have hGs : ∀ u ∈ S, HasScalarZetaCoefficients u (μ' u) f (c u) := fun u hu => (hS u hu).2.2.1
  have hRep : ∀ u ∈ S, Rep u f.n (c u) (P u) (Q u) := fun u hu => (hS u hu).2.2.2
  obtain ⟨g, vec0⟩ := s_LocalZetaFunction_St_vecC k f φ S M hCl hMd hLev fun u hu => ⟨a u, hSat φ hφ u hu⟩
  have vec : MatrixZetaIntegrals.Vec S M a φ := ⟨vec0.bc, vec0.inv, vec0.cen, vec0.ne, vec0.lev, fun v hv => by
    rw [← satake_parameters_unique k v f.n φ _ _ vec0.ne (vec0.loc v hv).1 (hSat φ hφ v hv)]; exact vec0.loc v hv⟩
  obtain ⟨c₀, hc₀, hA⟩ := s_ArchimedeanModels_St_poA k ℝ μ _ A f M 𝒰 S hSD.1 hMd hCS
  obtain ⟨c₂', hc₂', hBB⟩ := poB k ℝ μ _ A f M 𝒰 hSD hCS
  obtain ⟨c₁, d, hc₁, hdinf, hdP, hdu, hΦ⟩ := s_ArchimedeanModels_St_ftC k f.n D S μ' hD hμ'
  replace hdu : ∀ u ∉ S, ‖pv u d.val‖ = 1 := fun u hu => by rw [hdu u hu, hd D hD, hd0 u hu, pow_zero]
  obtain ⟨c₃, -, htE⟩ := s_ArchimedeanModels_St_tEF k ℝ μ _ A f.n hSD.1
  obtain ⟨cs, hcs0, hsd⟩ := hside k S μ' f φ M hμ' hCl hSl hSmp
  have ht0 : ∀ u, pv u M.val ≠ 0 := fun u => (M.isUnit.map (pv u)).ne_zero
  have htp : ∀ u, 0 < ‖pv u M.val‖ := fun u => norm_pos_iff.2 (ht0 u)
  choose ρ hρ using s_LocalZetaFunction_St_chr k
  obtain ⟨ω, hω, hAu⟩ := exists_unitary_centralChar_automorphic vec
  have PI := s_LocalZetaFunction_St_pi k f.n ω φ φ φ f.pos hω hAu hAu hAu
  obtain ⟨N, hN, hN0⟩ : ∃ N : ℝ, TranslatedInnerProduct φ φ 1 = N ∧ 0 < N := by
    have re : ((TranslatedInnerProduct φ φ 1).re : ℂ) = TranslatedInnerProduct φ φ 1 := conj_eq_iff_re.1 (by simpa using PI.2.2.1 1)
    exact ⟨_, re.symm, PI.2.2.2.1.lt_of_ne fun e => vec.ne (PI.2.2.2.2.1 (by rw [← re, ← e]; rfl))⟩
  obtain ⟨Ψ₁, hΨ₁⟩ : ∃ Ψ₁ : ∀ u : Pl k, Mx f.n (u.adicCompletion k) → ℂ, Ψ₁ = fun u => TruncatedTraceCharacter₂ u f.n (ρ u / ‖pv u M.val‖) := ⟨_, rfl⟩
  have htc : ∀ u ∈ S, ∀ e, tc u (μ' u) (Ψ₁ u) φ e = c u e * TranslatedInnerProduct φ φ 1 := fun u hu => by
    have := hμ' u
    rw [hΨ₁]
    exact tcE s_LocalZetaFunction_St_stR s_LocalZetaFunction_levelIffLocalLevel s_LocalZetaFunction_St_pi u (μ' u) f φ M (c u) (ρ u) (hρ u) hCl (hGs u hu) (hSl u hu) (hSmp u hu).1 ω hω hAu
  have hFv0 : ∀ u ∈ S, ∃ c₂ : ℝ, 0 < c₂ ∧ LocalMatrixFourierTransform₂ u (μ' u) (Ψ₁ u) = fun x => c₂ * IK u (pv u M.val) x := fun u hu => by
    have := hμ' u
    obtain ⟨-, c₂, -, hc₂, -, hFb⟩ := (s_LocalZetaFunction_St_loc2 k u f.n (μ' u) (pv u M.val) (ρ u) (hρ u) (ht0 u) (hSl u hu)).2
    rw [hΨ₁]
    exact ⟨c₂, hc₂, fourier_eq_const_mul_congruenceIndicator u (μ' u) _ _ c₂ hFb⟩
  choose! c₂ hc₂ hFv using hFv0
  have hΨTB : ∀ u ∈ S, Ψ₁ u ∈ TsF (u.adicCompletion k) f.n ∧ IsCongruenceBiInvariant u (pv u M.val) (Ψ₁ u) := fun u hu => by
    obtain ⟨hΨT, -, hΨB⟩ := s_LocalZetaFunction_St_ball k u f.n _ (ρ u) (pv u M.val) (ρ u / ‖pv u M.val‖) (hρ u) (hSl u hu).le (div_pos (hρ u).pos (htp u))
    rw [PsL_ball_eq_PsR] at hΨT hΨB
    rw [hΨ₁]
    have := (htp u).ne'
    exact ⟨hΨT, hΨB (le_of_eq (by field_simp))⟩
  have hIKT : ∀ u ∈ S, (IK u (pv u M.val) : Mx f.n _ → ℂ) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
    have := hμ' u
    exact (congruence_indicator_is_test_function k u f.n (μ' u) _ (ht0 u) (hSl u hu)).1
  have hL := gLV k f.n μ' S M a φ d (fun u => c₂ u) f.pos vec hSl hdinf (by rw [(adelic_analysis_logarithm_statement k).fin d S hdinf hdu]; exact Finset.sum_eq_zero fun u hu => by simp [hdP u hu])
    (unit_fix hMd hLev d hdinf hdP hdu)
  obtain ⟨σs, hsh⟩ := GeneralLinearForms.Proofs₂.GodementJacquetComparison.evV S (fun u s => (Q u).eval (qs u s) ≠ 0 ∧ ∑' e : ℤ, (1 : ℂ) ^ e * qe u f.n s e * c u e = (P u).eval (qs u s) / (Q u).eval (qs u s)) fun u hu => by
    obtain ⟨σ, h⟩ := s_LocalZetaFunction_St_shift k u f.n (c u) (P u) (Q u) 1 (hRep u hu) norm_one
    exact ⟨σ, fun s hs => ⟨by simpa using (h s hs).1, by simpa using (h s hs).2.2.1⟩⟩
  have hc₀' : (c₀ : ℂ) ≠ 0 := by exact_mod_cast hc₀.ne'
  have hn1 : (1 : ℝ) ≤ f.n := by exact_mod_cast f.pos
  have := ofReal_ne_zero.2 hcs0.ne'
  have := ofReal_ne_zero.2 hN0.ne'
  refine ⟨c₁ * (∏ u ∈ S, c₂ u) * c₂' / (cs * N ^ S.card * c₀), max ((f.n : ℝ) * f.n + 2) σs, by have := Finset.prod_pos hc₂; positivity, fun Ψ hΨ hF => ?_⟩
  obtain ⟨hs1, hs2⟩ := s_ArchimedeanModels_St_bTs k ℝ _ A f.n Ψ fun i => (hΨ i).2.1
  obtain ⟨hb'c, hb'd, hΦ'⟩ := hΦ _ hs1 hs2
  have hbd := rde _ hs1.continuous hs2
  have hTs : ∀ u ∈ S, Ψ₁ u ∈ TsF (u.adicCompletion k) f.n := fun u hu => (hΨTB u hu).1
  obtain ⟨hcont, hcsup, hftE⟩ := hΦ' Ψ₁ hTs
  have hTs' : ∀ u ∈ S, LocalMatrixFourierTransform₂ u (μ' u) (Ψ₁ u) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
    have := hμ' u
    exact s_LocalZetaFunction_St_fvT k u f.n (μ' u) _ (hTs u hu)
  have hcont' := s_LocalZetaFunction_St_sbC k f.n S (fun u => LocalMatrixFourierTransform₂ u (μ' u) (Ψ₁ u)) (tE (bT A fun i => Ψ i)) (fun u hu => (hTs' u hu).1) hb'c
  have hI : ∀ σ ≥ (f.n : ℝ) * f.n + 2, Integrable (fun y : G k f.n => AdelicProductTestFunction S Ψ₁ (bT A fun i => Ψ i) (MatrixZetaIntegrals.vec y.val) * exp (σ * lnd y)) Measure.haar ∧
      Integrable (fun y : G k f.n => ft (AdelicProductTestFunction S Ψ₁ (bT A fun i => Ψ i)) (MatrixZetaIntegrals.vec y.valᵀ) * exp (σ * lnd y)) Measure.haar := by
    intro σ hσ
    refine ⟨intg local_zeta_function_aux_one s_LocalZetaFunction_St_sbM _ _ _ hTs hbd hcont σ (by linarith), ?_⟩
    have h1 := (integrable_schwartzBruhat_transpose local_zeta_function_aux_one s_LocalZetaFunction_St_sbM _ _ _ hTs' hb'd hcont' σ (by linarith) d hdinf).const_mul (c₁ : ℂ)
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hftE]; ring
  obtain ⟨i₀⟩ : Nonempty (k →+* ℂ) := inferInstance
  have hv1 : ∀ X, (of X).det = 0 → (Ψ i₀ : GodementJacquet.Mx f.n ℝ → ℂ) X = 0 := fun X hX => by
    by_contra hne
    have := (hΨ i₀).2.2 (subset_tsupport _ hne)
    exact (Matrix.isUnit_iff_isUnit_det _).1 this |>.ne_zero hX
  obtain ⟨Z, bZ, hZ⟩ := s_EisensteinSums_godementJacquetContinuationNonsingular k f.n S M a φ 1 _ ((f.n : ℝ) * f.n + 2) f.pos vec isChar_one hcont hcsup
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
      simp only [schwartzBruhat_list_aux (adelic_analysis_basis_statement k) S l hl M hSl Ψ₁]
      have hT2 : ∀ u ∈ S, (if u ∈ l then IK u (pv u M.val) else Ψ₁ u) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
        by_cases h : u ∈ l
        · simp only [if_pos h]; exact hIKT u hu
        · simp only [if_neg h]; exact hTs u hu
      exact intg local_zeta_function_aux_one s_LocalZetaFunction_St_sbM _ _ _ hT2 hbd (hΦ' _ hT2).1 w.re (by linarith)
    have h1 := hsd 1 (fun _ => 1) (fun y => AdelicProductTestFunction S (fun _ _ => 1) (bT A fun i => Ψ i) (MatrixZetaIntegrals.vec y.val)) w isChar_one (fun u _ => characterAt_trivial u)
      ((s_LocalZetaFunction_St_sbC k f.n S _ _ (fun _ _ => IsLocallyConstant.const 1) hs1.continuous).comp contVec).measurable
      (fun u hu y x => (vec_mul_local_invariant adelicAnalysis_aux_three_holds u _ (schwartzBruhat_vanishing_condition u S hu _) y x).1) hwn Ψ₁ hΨTB hint1
    have hws : w - (f.n - 1) / 2 = s := by rw [hw]; ring
    simp only [MonoidHom.one_apply, mul_one] at h1 z1
    rw [hws, s_FunctionalEquationLevel_St_gRV k f.n S M a φ _ s w L f.pos vec hSl hs1.continuous hbd hsa hw hLp] at h1
    simp only [schwartzBruhat_eq_prod_mul S Ψ₁, localMatrix_vec_eq] at z1
    rw [h1] at z1
    have hQ0 : ∏ u ∈ S, (Q u).eval (qs u s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => (hsh s hsb u hu).1
    have hsum2 : ∏ u ∈ S, ∑' e : ℤ, (1 : ℂ) ^ e * qe u f.n s e * tc u (μ' u) (Ψ₁ u) φ e = (∏ u ∈ S, (P u).eval (qs u s)) / (∏ u ∈ S, (Q u).eval (qs u s)) * TranslatedInnerProduct φ φ 1 ^ S.card := by
      rw [← Finset.prod_div_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [← (hsh s hsb u hu).2, ← tsum_mul_right]
      congr 1; funext e; rw [htc u hu]; ring
    rw [hsum2, hA (fun i => Ψ i) (fun i => (Ψ i).continuous) φ hφ s w hw] at z1
    rw [← hw, z1, hN]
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
    rw [h1, hBB μ' Ψ φ hφ _ (neg_one_infinity_eq_prod_signs hMd hLev hAu.2.1 e fun v hv => he v hv φ hCl) s w hw, hN]
    push_cast
    field_simp
end

open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.FunctionalEquationLevel GeneralLinearForms.Proofs₂.LevelFunctionalEquation₃ FunctionalEquationConstants in
theorem explicitFunctionalEquationStep_holds : ExplicitFunctionalEquationStep := by
  intro side k _ _ _ _ μ A hsd f S a L μ' c P Q H u m d e hpar hL hμ' hS hH hPF hd hd0 he
  obtain ⟨M, 𝒰, φ, hφ, hMd, hCS, hSat, hφ0, hSm⟩ := s_FunctionalEquationLevel_St_csV k f S a hpar
  obtain ⟨r, σ, hr, hpo⟩ := poV side k μ A hsd f S M 𝒰 a μ' c P Q d e hd hd0 he φ hφ hMd hCS hSat hφ0 hμ'
    (fun u hu => ⟨(hSm u hu).1, (hSm u hu).2, (hS u hu).1, (hS u hu).2.1⟩)
  obtain ⟨hinv, h1, hip, hall⟩ := s_ArchimedeanParameters_St_GAc k ℝ _ A μ hsd f M 𝒰 L hCS hL
  obtain ⟨hc, hbd, hgg⟩ := hall φ hφ φ hφ
  have hm1 : (fun x : (k →+* ℂ) → GL (Fin f.n) ℝ => ip (fun g => φ (g * pj A x)) φ) 1 ≠ 0 := by
    simpa [h1] using hip φ hφ hφ0
  obtain ⟨Ψ, hC, hF, s0, hs0⟩ := eisenstein_sums_aux_five μ _ f.n L _ hsd hc hbd hgg hm1
  obtain ⟨J, hBS, hJ⟩ := hpo Ψ hC hF
  obtain ⟨σ₁, hl⟩ := s_ArchimedeanParameters_St_GAl ℝ μ _ f.n L _ hsd hc hbd hgg
  have hq : ∀ v : Pl k, 2 ≤ q v := (numberFieldPlaces_residueCard_holds k).1
  have hE := hPF.1.2.2
  have LA : ∀ s : ℂ, 2 < s.re → LR S a 1 s (H s / (s - 1 - u * I) ^ m) := by
    intro s hs
    have := hE s hs
    simpa [LR, SatakeSystemBackground.one, tensor_singleton_one₂] using this
  have LB : ∀ s : ℂ, 2 < s.re → LR S (iv a) 1 s (conj (H (conj s) / (conj s - 1 - u * I) ^ m)) := by
    intro s hs
    have hp := (hE (conj s) (by simpa using hs)).map (starRingEnd ℂ) Complex.continuous_conj
    unfold LR
    convert hp using 1
    funext v
    simp only [Function.comp, map_inv₀, Proofs₂.EulerFactorConjugation.eul_conj, Proofs₂.EulerFactorConjugation.conj_residueCard_cpow_conj, SatakeSystemBackground.one, tensor_singleton_one₂, Pi.one_apply, one_mul, iv]
    rw [((s_RankinSelbergIntegrals_St_ok0.api k).uni S a ⟨f, hpar⟩ v.1 v.2).1]
  refine ⟨r, hr, And.right (a := ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips H) ?_⟩
  refine core converseParameterLists_fo_holds s_ArchimedeanConverse_finiteOrderInStripsOfMulExpType H J (ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) (fun x => ip (fun g => φ (g * pj A x)) φ))
    (ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => ip (fun g => φ (g * pj A x⁻¹)) φ)) (pe S P) (pe S Q)
    (fun s => ∏ i, GaussianGammaProductLeft ℝ (L i) s) (fun s => ∏ i, GaussianGammaProductRight ℝ (L i) s) u 0 (max (max σ 2) (σ₁ + 1)) m _
    (le_trans (by norm_num) ((le_max_right σ 2).trans (le_max_left _ _))) hH hBS
    ((s_ArchimedeanParameters_St_GAe ℝ μ _ f.n _ hsd.1 hc).1 (fun i => Ψ i) hC) ⟨s0, hs0⟩ (eisenstein_sums_aux_four ℝ μ _ f.n (fun i => Ψ i) _ hsd.1 hC hbd)
    (prod_diff S (fun u => pq (q u) (P u)) fun u => differentiable_polynomial_cpow _ (hq u) _)
    (boundedInStrips_prod S (fun u => pq (q u) (Q u)) fun u => bs_pq _ (hq u) _)
    (prod_diff _ (fun i => GaussianGammaProductLeft ℝ (L i)) fun i => (gamma_factors_entire_gaussian_decay ℝ (L i)).1)
    (prod_diff _ (fun i => GaussianGammaProductRight ℝ (L i)) fun i => (gamma_factors_entire_gaussian_decay ℝ (L i)).2.1)
    (strip s_ArchimedeanConverse_finiteOrderInStripsOfMulExpType S (fun u => pq (q u) (P u)) (fun u => differentiable_polynomial_cpow _ (hq u) _) (fun u => exists_norm_pq_le_mul_exp _ (hq u) _)
      fun u hu => exists_pq_ne_zero _ (hq u) _ (hS u hu).2.2)
    ?_ ?_ ?_
  · intro s hs
    have a1 : σ < s.re := lt_of_le_of_lt ((le_max_left σ 2).trans (le_max_left _ _)) hs
    have a2 : 2 < s.re := lt_of_le_of_lt ((le_max_right σ 2).trans (le_max_left _ _)) hs
    exact (hJ s a1 _ _ (LA s a2) (LB s a2)).1
  · intro s hs
    have a1 : σ < s.re := lt_of_le_of_lt ((le_max_left σ 2).trans (le_max_left _ _)) hs
    have a2 : 2 < s.re := lt_of_le_of_lt ((le_max_right σ 2).trans (le_max_left _ _)) hs
    have e2 := (hJ s a1 _ _ (LA s a2) (LB s a2)).2
    simpa only [hinv, ofReal_zero, zero_mul, Complex.exp_zero, mul_one] using e2
  · intro s hs
    have h3 := hl Ψ hC (1 - s) (by
      have := lt_of_le_of_lt (le_max_right _ _) hs
      simp only [Complex.sub_re, Complex.one_re]; linarith)
    rw [sub_sub_cancel] at h3
    exact h3

end GeneralLinearForms.EpsilonFactors₂

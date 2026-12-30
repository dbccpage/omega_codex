import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.NonvanishingPoint
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.GodementJacquetMeasurability GeneralLinearForms.Proofs₂.GodementJacquetConvergence

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_dif → RankinSelbergIntegrals.St_log → LocalZetaFunction.St_chr → LocalZetaFunction.St_ball → LocalZetaFunction.TruncatedZetaOperatorStability → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.LocalTransformsPreserveTestFunctions → LocalZetaFunction.ClassFormIsLevelVector → LocalZetaFunction.SchwartzBruhatProductFourier → LocalZetaFunction.SchwartzBruhatProductMajorant → LocalZetaFunction.SchwartzBruhatProductIntegrable → LocalZetaFunction.AuxiliaryIntegralProperty → LocalZetaFunction.GodementJacquetCoefficientIntegral → ZetaIntegralSeveralPlaces → LocalZetaFunction.CoefficientsNotAllZero → LocalZetaFunction.St_cau → LocalZetaFunction.St_pi → GodementJacquetIntegralEulerProduct → GodementJacquetDualIntegralAtPlaces → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 →
  GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.CongruenceIndicatorIsTestFunction → LocalZetaFunction.St_shift → LocalZetaFunction.TranslatesPreserveClass → LocalZetaFunction.ZetaFactorEntireNonzero → LocalZetaFunction.SchwartzBruhatProductContinuous → LocalZetaFunction.TransformOfTestFunctionIsTest → LocalZetaFunction.St_unit → GodementJacquetContinuationAtPlaces := by
  intro hbas hdif hlog hchr hball hstR hlevj hloc2 _ hftB hsbM _ hintg hgzA hside hgne _ hpi hgjR hgjL hcmp hq1 _ _ _ _ _ _ hik hshift _ ha0D hsbC hfvT hunit
    k _ _ _ _ V μ f φ M c P Q hμ hCl hMd hLev hS hSmp hGs hRep
  by_cases hV : ∃ S₀ g₀, MatrixZetaIntegrals.Vec S₀ M g₀ φ
  swap
  · exact ⟨0, 0, fun T N χ e ζ g _ vec => absurd ⟨_, _, vec⟩ hV⟩
  obtain ⟨S₀, g₀, vec₀⟩ := hV
  obtain ⟨ε, b, hb, hA0d, w₀, hw₀⟩ := ha0D k f.n S₀ M g₀ φ f.pos vec₀
  obtain ⟨b', hb'c, hb'd, hft⟩ := hftB k f.n ε b hb
  have ht0 : ∀ u, pv u M.val ≠ 0 := fun u => (M.isUnit.map (pv u)).ne_zero
  have htp : ∀ u, 0 < ‖pv u M.val‖ := fun u => norm_pos_iff.2 (ht0 u)
  obtain ⟨c₀, hc₀, hsd⟩ := hside k V μ f φ M hμ hCl hS hSmp
  choose ρ hρ using hchr k
  obtain ⟨ω, hω, hAu⟩ := exists_unitary_centralChar_automorphic vec₀
  have hN0 : TranslatedInnerProduct φ φ 1 ≠ 0 := fun h => vec₀.ne ((hpi k f.n ω φ φ φ f.pos hω hAu hAu hAu).2.2.2.2.1 h)
  obtain ⟨Ψ₁, hΨ₁⟩ : ∃ Ψ₁ : ∀ u : Pl k, Mx f.n (u.adicCompletion k) → ℂ, Ψ₁ = fun u => TruncatedTraceCharacter₂ u f.n (ρ u / ‖pv u M.val‖) := ⟨_, rfl⟩
  have htc : ∀ u ∈ V, ∀ e, tc u (μ u) (Ψ₁ u) φ e = c u e * TranslatedInnerProduct φ φ 1 := fun u hu => by
    have := hμ u
    rw [hΨ₁]
    exact tcE hstR hlevj hpi u (μ u) f φ M (c u) (ρ u) (hρ u) hCl (hGs u hu) (hS u hu) (hSmp u hu).1 ω hω hAu
  have hq : ∀ u : Pl k, 1 < q u := fun u => by have := (hq1 k).1 u; linarith
  have hP : ∀ u ∈ V, P u ≠ 0 := fun u hu => by
    have := hμ u
    obtain ⟨e₀, he₀⟩ := (hGs u hu).1
    exact Pne u (hq u) f.n (c u) (P u) (Q u) (hRep u hu) e₀ he₀ (hgne k u (μ u) f (c u) φ (hGs u hu) hCl)
  obtain ⟨D, hD⟩ := hdif k
  have hFv0 : ∀ u ∈ V, ∃ c₂ : ℂ, LocalMatrixFourierTransform₂ u (μ u) (Ψ₁ u) = fun x => c₂ * IK u (pv u M.val) x := fun u hu => by
    have := hμ u
    obtain ⟨-, c₂, -, hc₂, -, hFb⟩ := (hloc2 k u f.n (μ u) (pv u M.val) (ρ u) (hρ u) (ht0 u) (hS u hu)).2
    rw [hΨ₁]
    exact ⟨c₂, fourier_eq_const_mul_congruenceIndicator u (μ u) _ _ c₂ hFb⟩
  choose! c₂ hFv using hFv0
  have hΨTB : ∀ u ∈ V, Ψ₁ u ∈ TsF (u.adicCompletion k) f.n ∧ IsCongruenceBiInvariant u (pv u M.val) (Ψ₁ u) := fun u hu => by
    obtain ⟨hΨT, -, hΨB⟩ := hball k u f.n _ (ρ u) (pv u M.val) (ρ u / ‖pv u M.val‖) (hρ u) (hS u hu).le (div_pos (hρ u).pos (htp u))
    rw [PsL_ball_eq_PsR] at hΨT hΨB
    rw [hΨ₁]
    have := (htp u).ne'
    exact ⟨hΨT, hΨB (le_of_eq (by field_simp))⟩
  have hIKT : ∀ u ∈ V, (IK u (pv u M.val) : Mx f.n _ → ℂ) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
    have := hμ u
    exact (hik k u f.n (μ u) _ (ht0 u) (hS u hu)).1
  have hbc : Continuous fun x => (b x : ℂ) := Complex.continuous_ofReal.comp hb.1.continuous
  obtain ⟨A, hAdef⟩ : ∃ A : ℂ → ℂ, A = fun s => c₀ * TranslatedInnerProduct φ φ 1 ^ V.card * A0 M (fun x => (b x : ℂ)) φ (s + (f.n - 1) / 2) := ⟨_, rfl⟩
  have hAd : Differentiable ℂ A := by
    rw [hAdef]; exact (hA0d.comp (differentiable_id.add_const _)).const_mul _
  have hAne : A ≠ 0 := by
    intro h
    have := congrFun h (w₀ - (f.n - 1) / 2)
    rw [hAdef] at this
    simp only [sub_add_cancel, Pi.zero_apply] at this
    exact mul_ne_zero (mul_ne_zero hc₀ (pow_ne_zero _ hN0)) hw₀ this
  refine ⟨A, fun s => B0 ∅ M μ b' φ (s + (f.n - 1) / 2), fun T N χ e ζ g tw vec => ?_⟩
  have hVP : V ⊆ V ∪ T := Finset.subset_union_left
  obtain ⟨c₁, d, hc₁, hdinf, hdP, -, hΦ⟩ := hft D (V ∪ T) μ hD hμ
  have hTs := PsV_mem_TsF V T M N χ Ψ₁ (fun u hu => (hΨTB u hu).1) tw.ts
  obtain ⟨hcont, hcs, hftE⟩ := hΦ _ hTs
  have hTs' : ∀ u ∈ V ∪ T, LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ Ψ₁ u) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
    have := hμ u
    exact hfvT k u f.n (μ u) _ (hTs u hu)
  have hcont' := hsbC k f.n (V ∪ T) (fun u => LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ Ψ₁ u)) b' (fun u hu => (hTs' u hu).1) hb'c
  have hI : ∀ σ ≥ (f.n : ℝ) * f.n + 2, Integrable (fun y : G k f.n => AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ Ψ₁) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val) * exp (σ * lnd y)) Measure.haar ∧
      Integrable (fun y : G k f.n => ft (AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ Ψ₁) (fun x => (b x : ℂ))) (MatrixZetaIntegrals.vec y.valᵀ) * exp (σ * lnd y)) Measure.haar := by
    intro σ hσ
    refine ⟨intg hintg hsbM _ _ _ hTs (bump_decay₂ ε b hb) hcont σ (by linarith), ?_⟩
    have h1 := (integrable_schwartzBruhat_transpose hintg hsbM _ _ _ hTs' hb'd hcont' σ (by linarith) d hdinf).const_mul (c₁ : ℂ)
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hftE]; ring
  obtain ⟨l, hl⟩ := tw.dj.2
  have hlv : l ∉ V := fun h => Finset.disjoint_left.1 tw.dj.1 h hl
  have hlP : l ∈ V ∪ T := Finset.mem_union_right _ hl
  obtain ⟨Z', dZ', hZ'⟩ := hgzA k f.n (V ∪ T) M g φ χ _ l ((f.n : ℝ) * f.n + 2) f.pos vec tw.ch hcont hcs
    (fun x hx => ⟨schwartzBruhat_eq_zero_of_det_eq_zero V T M N χ _ _ _ l hl hlP hlv x hx, by
      rw [hftE, productFunction_scaled_eq_zero_of_det_eq_zero (V ∪ T) _ b' l hlP d (hdP l hlP) ?_ x hx, mul_zero]
      obtain ⟨a, ha⟩ := tw.sup l hl
      refine ⟨a, fun y hy => ?_⟩
      rw [localTestFunction_of_not_mem _ _ _ _ _ _ hlv, if_pos hl] at hy
      obtain ⟨κ, -, hκ⟩ := ha y hy
      exact ⟨κ, hκ⟩⟩) hI
  obtain ⟨κ, hκ, hR⟩ := hgjR k f.n μ V T M N χ e ζ g φ ε b f.pos tw vec hS hb
  obtain ⟨cL, b₁, hL⟩ := hgjL k f.n μ V T M N χ e ζ g φ b' d c₂ f.pos hμ tw vec hS hb'c hb'd hdinf hdP
  have hζ : ∀ u ∈ V, ‖ζ u‖ = 1 := fun u hu => chn tw.ch (tw.atv u hu)
  obtain ⟨σs, hsh⟩ := evV V (fun u s => (Q u).eval (ζ u * qs u s) ≠ 0 ∧ ∑' e : ℤ, ζ u ^ e * qe u f.n s e * c u e = (P u).eval (ζ u * qs u s) / (Q u).eval (ζ u * qs u s)) fun u hu => by
    obtain ⟨σ, h⟩ := hshift k u f.n (c u) (P u) (Q u) (ζ u) (hRep u hu) (hζ u hu)
    exact ⟨σ, fun s hs => ⟨(h s hs).1, (h s hs).2.2.1⟩⟩
  have hn1 : (1 : ℝ) ≤ f.n := by exact_mod_cast f.pos
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have id1 : ∀ s : ℂ, max ((f.n : ℝ) * f.n + 2) σs < s.re → ∀ L : ℂ, HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L →
      (∏ u ∈ V, (Q u).eval (ζ u * qs u s)) * (Z' (s + (f.n - 1) / 2) / κ) = (∏ u ∈ V, (P u).eval (ζ u * qs u s)) * A s * L := by
    intro s hs L hLp
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s + (f.n - 1) / 2 := ⟨_, rfl⟩
    have hs1 : (f.n : ℝ) * f.n + 2 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hs2 : σs < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have hwre : w.re = s.re + ((f.n : ℝ) - 1) / 2 := by simp [hw]
    have hw0 : (f.n : ℝ) * f.n + 2 ≤ w.re := by rw [hwre]; linarith
    have hwn : (f.n : ℝ) ≤ w.re := by nlinarith
    have z1 := (hZ' w hw0).1
    have hint1 : ∀ l ⊆ V, Integrable (fun y : G k f.n => (∏ u ∈ V \ l, Ψ₁ u (gv u y).val) * (AvV l f.n M).indicator (fun _ => (1 : ℂ)) y * AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ fun _ _ => 1) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val) * exp ((w.re : ℂ) * lnd y)) Measure.haar := by
      intro l hl
      simp only [schwartzBruhat_list_aux (hbas k) V T l hl M N hS χ Ψ₁ (V ∪ T) hVP]
      have hT2 := PsV_mem_TsF V T M N χ (fun u => if u ∈ l then IK u (pv u M.val) else Ψ₁ u) (fun u hu => by
        by_cases h : u ∈ l
        · simp only [if_pos h]; exact hIKT u hu
        · simp only [if_neg h]; exact (hΨTB u hu).1) tw.ts
      exact intg hintg hsbM _ _ _ hT2 (bump_decay₂ ε b hb) (hΦ _ hT2).1 w.re (by linarith)
    have h1 := hsd χ ζ (fun y => AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ fun _ _ => 1) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val)) w tw.ch tw.atv
      ((hsbC k f.n (V ∪ T) _ _ (isLocallyConstant_localTestFunction V T M N χ _ (fun _ _ => IsLocallyConstant.const 1) tw.ts) hbc).comp contVec).measurable
      (fun u hu y x => (vec_mul_local_invariant hcmp u _ (schwartzBruhat_vanishing_condition u V T M N χ (V ∪ T) hu (hVP hu) _) y x).1) hwn Ψ₁ hΨTB hint1
    have hws : w - (f.n - 1) / 2 = s := by rw [hw]; ring
    rw [hws, hR s w L hs1 hw hLp] at h1
    simp only [schwartzBruhat_localTestFunction_eq_prod_mul V T M N χ Ψ₁ (V ∪ T) hVP, localMatrix_vec_eq] at z1
    rw [h1] at z1
    have hQ0 : ∏ u ∈ V, (Q u).eval (ζ u * qs u s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => (hsh s hs2 u hu).1
    have hsum2 : ∏ u ∈ V, ∑' e : ℤ, ζ u ^ e * qe u f.n s e * tc u (μ u) (Ψ₁ u) φ e = (∏ u ∈ V, (P u).eval (ζ u * qs u s)) / (∏ u ∈ V, (Q u).eval (ζ u * qs u s)) * TranslatedInnerProduct φ φ 1 ^ V.card := by
      rw [← Finset.prod_div_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [← (hsh s hs2 u hu).2, ← tsum_mul_right]
      congr 1; funext e; rw [htc u hu]; ring
    rw [hsum2] at z1
    rw [← hw, z1, hAdef]
    simp only [← hw]
    field_simp
  have id2 : ∀ s : ℂ, max ((f.n : ℝ) * f.n + 2) σs < s.re → ∀ L' : ℂ, HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
      Z' (1 - s + (f.n - 1) / 2) / κ = c₁ * cL / κ * exp (b₁ * s) * B0 ∅ M μ b' φ (s + (f.n - 1) / 2) * L' := by
    intro s hs L' hLp'
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s + (f.n - 1) / 2 := ⟨_, rfl⟩
    have hs1 : (f.n : ℝ) * f.n + 2 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hwre : w.re = s.re + ((f.n : ℝ) - 1) / 2 := by simp [hw]
    have hw0 : (f.n : ℝ) * f.n + 2 ≤ w.re := by rw [hwre]; linarith
    have z2 := (hZ' w hw0).2
    have e0 : (1 : ℂ) - s + (f.n - 1) / 2 = f.n - w := by rw [hw]; ring
    have h1 := hL s w L' hs1 hw hLp'
    rw [localFourier_localTestFunction V T M N χ Ψ₁ μ c₂ hFv] at h1
    rw [e0, z2, ← hw]
    simp only [hftE]
    have e1 : ∀ y : G k f.n, (c₁ : ℂ) * AdelicProductTestFunction (V ∪ T) (fun u => LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ Ψ₁ u)) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)
        = (c₁ : ℂ) * (AdelicProductTestFunction (V ∪ T) (fun u => LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ Ψ₁ u)) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)) := fun y => by ring
    simp only [e1]
    rw [integral_const_mul, h1]
    field_simp
  have he1 : ∀ u ∉ V ∪ T, ‖e u‖ = 1 := fun u hu => chn tw.ch (tw.un u hu)
  have h2 : ∀ s : ℂ, max ((f.n : ℝ) * f.n + 2) σs < s.re → 2 < s.re := fun s hs => by
    have := lt_of_le_of_lt (le_max_left _ _) hs
    nlinarith
  have dZ : Differentiable ℂ fun s => Z' (s + (f.n - 1) / 2) / κ := (dZ'.comp (differentiable_id.add_const _)).div_const _
  have hZne : (fun s => Z' (s + (f.n - 1) / 2) / κ) ≠ 0 := by
    intro h
    obtain ⟨s, hs, hPs, hAs⟩ := nzV V (fun u _ => hq u) A hAd hAne P hP ζ hζ (max ((f.n : ℝ) * f.n + 2) σs)
    obtain ⟨L, hL0, hLp⟩ := (exists_hasProd_inv_eulerFactor_ne_zero hlog hunit f.pos vec e he1 s (h2 s hs)).1
    have h3 := id1 s hs L hLp
    rw [show Z' (s + (f.n - 1) / 2) / κ = 0 from congrFun h s, mul_zero] at h3
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 hPs) hAs) hL0 h3.symm
  refine ⟨fun s => Z' (s + (f.n - 1) / 2) / κ, c₁ * cL / κ, b₁, max ((f.n : ℝ) * f.n + 2) σs, dZ, hZne, ?_, fun s hs L L' hLp hLp' => ⟨id1 s hs L hLp, id2 s hs L' hLp'⟩⟩
  intro h0
  apply hZne
  have h4 := entire_eq_zero_of_eq_zero_on_halfPlane (fun s => Z' (1 - s + (f.n - 1) / 2) / κ) (dZ.comp (differentiable_id.const_sub 1)) _ fun s hs => by
    obtain ⟨L', -, hLp'⟩ := (exists_hasProd_inv_eulerFactor_ne_zero hlog hunit f.pos vec e he1 s (h2 s hs)).2
    rw [id2 s hs L' hLp', h0]; ring
  funext s
  have := congrFun h4 (1 - s)
  simpa using this

import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.DualEulerProduct
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.GodementJacquetMeasurability

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_dif → RankinSelbergIntegrals.St_log → St_chr → St_ball → TruncatedZetaOperatorStability → LevelIffLocalLevel → LocalTransformsPreserveTestFunctions → ClassFormIsLevelVector → SchwartzBruhatProductFourier → SchwartzBruhatProductMajorant → AuxiliaryIntegralProperty → GodementJacquetCoefficientIntegral → St_side → CoefficientsNotAllZero → St_cau → St_pi → GodementJacquetIntegralOffPlace → GodementJacquetDualIntegral → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → CongruenceIndicatorIsTestFunction → St_shift → TranslatesPreserveClass → ZetaFactorEntireNonzero → SchwartzBruhatProductContinuous → TransformOfTestFunctionIsTest → LocalZetaFunction.St_unit → GodementJacquetExplicitEquation := by
  intro hbas hdif hlog hchr hball hstR hlevj hloc2 _ hftB hsbM hintg hgzA hside hgne _ hpi hgjR hgjL hcmp hq1 _ _ _ _ _ _ hik hshift _ ha0D hsbC hfvT hunit
    k _ _ _ _ v μ f φ S M c P Q hμ hv hCl hMd hLev hS hSmp hGs hRep
  by_cases hV : ∃ S₀ g₀, MatrixZetaIntegrals.Vec S₀ M g₀ φ
  swap
  · exact ⟨0, 0, fun T N χ e ζ g _ vec => absurd ⟨_, _, vec⟩ hV⟩
  obtain ⟨S₀, g₀, vec₀⟩ := hV
  have := hμ v
  obtain ⟨ε, b, hb, hA0d, w₀, hw₀⟩ := ha0D k f.n S₀ M g₀ φ f.pos vec₀
  obtain ⟨b', hb'c, hb'd, hft⟩ := hftB k f.n ε b hb
  have hlt : ‖pv v M.val‖ < 1 := hS v hv
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have htp : 0 < ‖pv v M.val‖ := norm_pos_iff.2 ht0
  obtain ⟨c₀, hc₀, hsd⟩ := hside k v (μ v) f φ M hCl hlt hSmp
  obtain ⟨ρ, hρ⟩ := hchr k v
  obtain ⟨ω, hω, hAu⟩ := exists_unitary_centralChar_automorphic vec₀
  have hN0 : TranslatedInnerProduct φ φ 1 ≠ 0 := fun h => vec₀.ne ((hpi k f.n ω φ φ φ f.pos hω hAu hAu hAu).2.2.2.2.1 h)
  have htc := tcE hstR hlevj hpi v (μ v) f φ M c ρ hρ hCl hGs hlt hSmp.1 ω hω hAu
  have hq : 1 < q v := by have := (hq1 k).1 v; linarith
  obtain ⟨e₀, he₀⟩ := hGs.1
  have hP : P ≠ 0 := Pne v hq f.n c P Q hRep e₀ he₀ (hgne k v (μ v) f c φ hGs hCl)
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨-, c₂, -, hc₂, -, hFb⟩ := (hloc2 k v f.n (μ v) (pv v M.val) ρ hρ ht0 hlt).2
  have hFv := fourier_eq_const_mul_congruenceIndicator v (μ v) _ _ c₂ hFb
  have hR0 : 0 < ρ / ‖pv v M.val‖ := div_pos hρ.pos htp
  obtain ⟨hΨT, -, hΨB⟩ := hball k v f.n _ ρ (pv v M.val) (ρ / ‖pv v M.val‖) hρ hlt.le hR0
  rw [PsL_ball_eq_PsR] at hΨT hΨB
  have hBi : IsCongruenceBiInvariant v (pv v M.val) (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) := hΨB (le_of_eq (by field_simp))
  have hbc : Continuous fun x => (b x : ℂ) := Complex.continuous_ofReal.comp hb.1.continuous
  obtain ⟨A, hAdef⟩ : ∃ A : ℂ → ℂ, A = fun s => c₀ * TranslatedInnerProduct φ φ 1 * A0 M (fun x => (b x : ℂ)) φ (s + (f.n - 1) / 2) := ⟨_, rfl⟩
  have hAd : Differentiable ℂ A := by
    rw [hAdef]; exact (hA0d.comp (differentiable_id.add_const _)).const_mul _
  have hAne : A ≠ 0 := by
    intro h
    have := congrFun h (w₀ - (f.n - 1) / 2)
    rw [hAdef] at this
    simp only [sub_add_cancel, Pi.zero_apply] at this
    exact mul_ne_zero (mul_ne_zero hc₀ hN0) hw₀ this
  refine ⟨A, fun s => B0 (S.erase v) M μ b' φ (s + (f.n - 1) / 2), fun T N χ e ζ g tw vec => ?_⟩
  have hvP : v ∈ S ∪ T := Finset.mem_union_left _ hv
  obtain ⟨c₁, d, hc₁, hdinf, hdP, -, hΦ⟩ := hft D (S ∪ T) μ hD hμ
  have hTs := PsW_mem_TsF hik v S T M N χ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) μ hμ hΨT tw.ts hS
  obtain ⟨hcont, hcs, hftE⟩ := hΦ _ hTs
  have hTs' : ∀ u ∈ S ∪ T, LocalMatrixFourierTransform₂ u (μ u) (PsW v T M N χ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) u) ∈ TsF (u.adicCompletion k) f.n := fun u hu => by
    have := hμ u
    exact hfvT k u f.n (μ u) _ (hTs u hu)
  have hcont' := hsbC k f.n (S ∪ T) (fun u => LocalMatrixFourierTransform₂ u (μ u) (PsW v T M N χ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) u)) b' (fun u hu => (hTs' u hu).1) hb'c
  have hI : ∀ σ ≥ (f.n : ℝ) * f.n + 2, Integrable (fun y : G k f.n => AdelicProductTestFunction (S ∪ T) (PsW v T M N χ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖))) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val) * exp (σ * lnd y)) Measure.haar ∧
      Integrable (fun y : G k f.n => ft (AdelicProductTestFunction (S ∪ T) (PsW v T M N χ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖))) (fun x => (b x : ℂ))) (MatrixZetaIntegrals.vec y.valᵀ) * exp (σ * lnd y)) Measure.haar := by
    intro σ hσ
    refine ⟨intg hintg hsbM _ _ _ hTs (bump_decay₂ ε b hb) hcont σ (by linarith), ?_⟩
    have h1 := (integrable_schwartzBruhat_transpose hintg hsbM _ _ _ hTs' hb'd hcont' σ (by linarith) d hdinf).const_mul (c₁ : ℂ)
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hftE]; ring
  obtain ⟨l, hl⟩ := tw.dj.2
  have hlv : l ≠ v := fun h => Finset.disjoint_left.1 tw.dj.1 hv (h ▸ hl)
  have hlP : l ∈ S ∪ T := Finset.mem_union_right _ hl
  obtain ⟨Z', dZ', hZ'⟩ := hgzA k f.n (S ∪ T) M g φ χ _ l ((f.n : ℝ) * f.n + 2) f.pos vec tw.ch hcont hcs
    (fun x hx => ⟨productFunction_eq_zero_of_det_eq_zero v T M N χ _ _ _ l hl hlP hlv x hx, by
      rw [hftE, productFunction_scaled_eq_zero_of_det_eq_zero (S ∪ T) _ b' l hlP d (hdP l hlP) ?_ x hx, mul_zero]
      obtain ⟨a, ha⟩ := tw.sup l hl
      refine ⟨a, fun y hy => ?_⟩
      rw [localTestFunction_of_ne _ _ _ _ _ _ hlv, if_pos hl] at hy
      obtain ⟨κ, -, hκ⟩ := ha y hy
      exact ⟨κ, hκ⟩⟩) hI
  obtain ⟨κ, hκ, hR⟩ := hgjR k v f.n μ S T M N χ e ζ g φ ε b f.pos hv tw vec hS hb
  obtain ⟨cL, b₁, hL⟩ := hgjL k v f.n μ S T M N χ e ζ g φ b' d (c₂ : ℂ) f.pos hv hμ tw vec hS hb'c hb'd hdinf hdP
  have hζ : ‖ζ‖ = 1 := chn tw.ch tw.atv
  obtain ⟨σs, hsh⟩ := hshift k v f.n c P Q ζ hRep hζ
  have hn1 : (1 : ℝ) ≤ f.n := by exact_mod_cast f.pos
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have id1 : ∀ s : ℂ, max ((f.n : ℝ) * f.n + 2) σs < s.re → ∀ L : ℂ, HasProd (fun u : {u // u ∉ S ∪ T} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L →
      Q.eval (ζ * qs v s) * (Z' (s + (f.n - 1) / 2) / κ) = P.eval (ζ * qs v s) * A s * L := by
    intro s hs L hLp
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s + (f.n - 1) / 2 := ⟨_, rfl⟩
    have hs1 : (f.n : ℝ) * f.n + 2 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hs2 : σs < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have hwre : w.re = s.re + ((f.n : ℝ) - 1) / 2 := by simp [hw]
    have hw0 : (f.n : ℝ) * f.n + 2 ≤ w.re := by rw [hwre]; linarith
    have hwn : (f.n : ℝ) ≤ w.re := by nlinarith
    have z1 := (hZ' w hw0).1
    have hint1 : Integrable (fun y : G k f.n => TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖) (gv v y).val * AdelicProductTestFunction (S ∪ T) (PsW v T M N χ fun _ => 1) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val) * exp ((w.re : ℂ) * lnd y)) Measure.haar := by
      have := (hI w.re hw0).1
      simpa only [productFunction_eq_local_mul v T M N χ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) (S ∪ T) hvP, localMatrix_vec_eq] using this
    have h1 := hsd χ ζ (fun y => AdelicProductTestFunction (S ∪ T) (PsW v T M N χ fun _ => 1) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val)) w tw.ch tw.atv
      ((hsbC k f.n (S ∪ T) _ _ (isLocallyConstant_localTestFunction₂ hik v S T M N χ _ μ hμ (IsLocallyConstant.const 1) tw.ts hS) hbc).comp contVec).measurable
      (fun y x => (vec_mul_local_invariant hcmp v _ (schwartzBruhat_vanishing_condition v T M N χ (S ∪ T) hvP _) y x).1) hwn _ hΨT hBi hint1
    have hws : w - (f.n - 1) / 2 = s := by rw [hw]; ring
    rw [hws, hR s w L hs1 hw hLp] at h1
    simp only [productFunction_eq_local_mul v T M N χ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) (S ∪ T) hvP, localMatrix_vec_eq] at z1
    rw [h1] at z1
    obtain ⟨hQ0, -, hsum, -⟩ := hsh s hs2
    have hsum2 : ∑' e : ℤ, ζ ^ e * qe v f.n s e * tc v (μ v) (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) φ e = P.eval (ζ * qs v s) / Q.eval (ζ * qs v s) * TranslatedInnerProduct φ φ 1 := by
      rw [← hsum, ← tsum_mul_right]
      congr 1; funext e; rw [htc]; ring
    rw [hsum2] at z1
    rw [← hw, z1, hAdef]
    simp only [← hw]
    field_simp
  have id2 : ∀ s : ℂ, max ((f.n : ℝ) * f.n + 2) σs < s.re → ∀ L' : ℂ, HasProd (fun u : {u // u ∉ S ∪ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
      Z' (1 - s + (f.n - 1) / 2) / κ = c₁ * cL / κ * exp (b₁ * s) * B0 (S.erase v) M μ b' φ (s + (f.n - 1) / 2) * L' := by
    intro s hs L' hLp'
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s + (f.n - 1) / 2 := ⟨_, rfl⟩
    have hs1 : (f.n : ℝ) * f.n + 2 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hwre : w.re = s.re + ((f.n : ℝ) - 1) / 2 := by simp [hw]
    have hw0 : (f.n : ℝ) * f.n + 2 ≤ w.re := by rw [hwre]; linarith
    have z2 := (hZ' w hw0).2
    have e0 : (1 : ℂ) - s + (f.n - 1) / 2 = f.n - w := by rw [hw]; ring
    have h1 := hL s w L' hs1 hw hLp'
    rw [← hFv, ← Fv_PsW_eq_update] at h1
    rw [e0, z2, ← hw]
    simp only [hftE]
    have e1 : ∀ y : G k f.n, (c₁ : ℂ) * AdelicProductTestFunction (S ∪ T) (fun u => LocalMatrixFourierTransform₂ u (μ u) (PsW v T M N χ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) u)) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)
        = (c₁ : ℂ) * (AdelicProductTestFunction (S ∪ T) (fun u => LocalMatrixFourierTransform₂ u (μ u) (PsW v T M N χ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) u)) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)) := fun y => by ring
    simp only [e1]
    rw [integral_const_mul, h1]
    field_simp
  have he1 : ∀ u ∉ S ∪ T, ‖e u‖ = 1 := fun u hu => chn tw.ch (tw.un u hu)
  have h2 : ∀ s : ℂ, max ((f.n : ℝ) * f.n + 2) σs < s.re → 2 < s.re := fun s hs => by
    have := lt_of_le_of_lt (le_max_left _ _) hs
    nlinarith
  have dZ : Differentiable ℂ fun s => Z' (s + (f.n - 1) / 2) / κ := (dZ'.comp (differentiable_id.add_const _)).div_const _
  have hZne : (fun s => Z' (s + (f.n - 1) / 2) / κ) ≠ 0 := by
    intro h
    obtain ⟨s, hs, hPs, hAs⟩ := nz v hq A hAd hAne P hP ζ hζ (max ((f.n : ℝ) * f.n + 2) σs)
    obtain ⟨L, hL0, hLp⟩ := (exists_hasProd_inv_eulerFactor_ne_zero hlog hunit f.pos vec e he1 s (h2 s hs)).1
    have h3 := id1 s hs L hLp
    rw [show Z' (s + (f.n - 1) / 2) / κ = 0 from congrFun h s, mul_zero] at h3
    exact mul_ne_zero (mul_ne_zero hPs hAs) hL0 h3.symm
  refine ⟨fun s => Z' (s + (f.n - 1) / 2) / κ, c₁ * cL / κ, b₁, max ((f.n : ℝ) * f.n + 2) σs, dZ, hZne, ?_, fun s hs L L' hLp hLp' => ⟨id1 s hs L hLp, id2 s hs L' hLp'⟩⟩
  intro h0
  apply hZne
  have h4 := entire_eq_zero_of_eq_zero_on_halfPlane (fun s => Z' (1 - s + (f.n - 1) / 2) / κ) (dZ.comp (differentiable_id.const_sub 1)) _ fun s hs => by
    obtain ⟨L', -, hLp'⟩ := (exists_hasProd_inv_eulerFactor_ne_zero hlog hunit f.pos vec e he1 s (h2 s hs)).2
    rw [id2 s hs L' hLp', h0]; ring
  funext s
  have := congrFun h4 (1 - s)
  simpa using this

import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.RestrictedIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetRightSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions (mg productFunction_vec_eq_ite_prod b_dec integrand_invariant_congruenceSubgroup h0_inv)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem localTestFunction_mem_testFunctions (hlcF : GodementJacquet.AdicCompletionProperMeasure) (hik : GeneralLinearForms.LocalZetaFunction.CongruenceIndicatorIsTestFunction) (V T : Finset (Pl k)) (hd : Disjoint V T) (M N : (Ad k)ˣ) (hM : ∀ u ∈ V, ‖pv u M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ)
    (hts : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) : ∀ u ∈ V ∪ T, SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val)) u ∈ TsF (u.adicCompletion k) n := by
  intro u hu
  rcases Finset.mem_union.1 hu with h | h
  · rw [localTestFunction_of_mem V T M N χ _ u h]
    obtain ⟨μ₀, hμ₀⟩ := (hlcF k u).2.1
    have hne : pv u M.val ≠ 0 := by
      intro h0
      have h1 : pv u M.val * pv u (M⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact (@hik k _ _ u n μ₀ hμ₀ (pv u M.val) hne (hM u h)).1
  · rw [restrictedTestFunction_apply_of_mem V T M N χ _ u (Finset.disjoint_right.1 hd h) h]
    exact hts u h

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → MatrixZetaIntegrals.St_mc → LocalZetaFunction.SchwartzBruhatProductMajorant → LocalZetaFunction.SchwartzBruhatProductContinuous → LocalZetaFunction.AuxiliaryIntegralProperty → LocalZetaFunction.SchwartzBruhatProductIntegrable → LocalZetaFunction.ZetaIntegralEulerProduct → LocalZetaFunction.CongruenceIndicatorIsTestFunction → LocalZetaFunction.CharacterTrivialOnUnitIdeles → LocalZetaFunction.St_idx → GeneralLinearForms.GammaMultiplicativity.GodementJacquetIntegralEulerProduct := by
  intro hbas hln hc hlcF hmc _ _ _ hsbI hsbE hik hchP hidx k _ _ _ n μ V T M N χ e ζ g φ ε b hn htw hvec hM hB
  have hb := hbas k
  have hMc := hmc k n (V ∪ T) M g φ hn hvec
  obtain ⟨κ, hκ, hI⟩ := hidx k n T M N htw.lv
  refine ⟨κ, hκ, fun s w L hs hw hL => ?_⟩
  have bC : Continuous (fun x => ((b x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hB.1.continuous
  have hTs := localTestFunction_mem_testFunctions hlcF hik V T htw.dj.1 M N hM χ htw.ts
  have hBc : Bc (fun y : G k n => TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) := by
    obtain ⟨C, hC⟩ := hMc.bc.2
    refine ⟨hMc.bc.1.mul (htw.ch.cont.comp GeneralLinearForms.Proofs₂.PairingPeriod.det_cont), C, fun y => ?_⟩
    rw [norm_mul, htw.ch.abs, mul_one]; exact hC y
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hwre : (n : ℝ) * n + 1 < w.re := by
    rw [hw]; simp; linarith
  have hint := (hsbI k n (V ∪ T) (SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val))) (fun x => ((b x : ℝ) : ℂ)) 1 _ w hTs bC (b_dec ε b hB) (by simp) hBc hwre).1
  have hJ : ∀ y : G k n, AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val))) (fun x => ((b x : ℝ) : ℂ)) (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) =
      if ∀ u ∉ V ∪ T, MatrixZetaIntegrals.Inv (gv u y) then (((b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) : ℝ) : ℂ) * ∏ u ∈ V ∪ T, SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val)) u (mg u y)) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) else 0 := by
    intro y
    rw [productFunction_vec_eq_ite_prod]
    split_ifs <;> simp
  have h1 : ∫ y in AvV V n M, AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ fun _ _ => 1) (fun x => ((b x : ℝ) : ℂ)) (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
      ∫ y : G k n, AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val))) (fun x => ((b x : ℝ) : ℂ)) (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar := by
    rw [← integral_indicator (avV_meas hb (hc k n) V M)]
    congr 1
    funext y
    rw [Set.indicator_apply, schwartzBruhat_localTestFunction_eq_ite hb V T htw.dj.1 M N hM χ]
    split_ifs <;> simp
  rw [h1]
  simp only [Units.val_one, one_mul] at hint
  simp only [hJ] at hint ⊢
  have h2 := hsbE k n (V ∪ T) M g (TranslatedInnerProduct φ φ) χ e (fun y => ((b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) : ℝ) : ℂ) * ∏ u ∈ V ∪ T, SeveralPlaceTestFunctions V T M N χ (fun u => IK u (pv u M.val)) u (mg u y)) s w L hMc htw.ch
    (fun u hu => ⟨htw.un u hu, (hvec.loc u hu).1.1, (hvec.loc u hu).2.1, (hvec.loc u hu).2.2⟩)
    (fun u hu x y => h0_inv (hc k n) (V ∪ T) _ (fun x => ((b x : ℝ) : ℂ)) u hu x y) (by nlinarith) hw hint hL
  rw [h2, step5 hb hc hchP V T htw.dj.1 M N hM (fun u hu => hvec.lev.1.2.2 u (by simpa using hu)) htw.lv χ e ζ htw.ch htw.tr htw.atv htw.un (fun x => ((b x : ℝ) : ℂ)) (TranslatedInnerProduct φ φ) w,
    hI _ (fun l _ x hx y => integrand_invariant_congruenceSubgroup hb hc hln M (fun x => ((b x : ℝ) : ℂ)) (TranslatedInnerProduct φ φ) hMc.lev w l x hx y)]
  unfold A0
  ring

end GeneralLinearForms.Proofs₂.GodementJacquetRightSide

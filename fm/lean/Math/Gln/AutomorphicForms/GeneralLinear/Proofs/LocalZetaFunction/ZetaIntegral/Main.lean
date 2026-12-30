import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.IntegrandReduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem b_dec (ε : ℝ) (b : (Fin (n * n) → EE k) → ℝ) (hB : MatrixZetaIntegrals.Bump (k := k) (n := n) ε b) : ∀ N : ℕ, ∃ C, ∀ u, ‖((b u : ℝ) : ℂ)‖ * (1 + ‖u‖) ^ N ≤ C := by
  intro N
  have bcont : Continuous b := hB.1.continuous
  have bsupp : HasCompactSupport b := by
    refine HasCompactSupport.intro (isCompact_closedBall (GeneralLinearForms.MatrixZetaIntegrals.vec 1) ε) (fun x hx => ?_)
    by_contra h
    exact hx (mem_closedBall_iff_norm.mpr ((hB.2.2 x).2 h))
  obtain ⟨C2, hC2⟩ := (bcont.mul ((continuous_const.add continuous_norm).pow N)).bounded_above_of_compact_support (bsupp.mul_right (f' := fun x => (1 + ‖x‖) ^ N))
  refine ⟨C2, fun u => ?_⟩
  have : ‖b u * (1 + ‖u‖) ^ N‖ ≤ C2 := hC2 u
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖u‖)] at this
  rwa [Complex.norm_real]

theorem localTestFunction_mem_testFunctions₂ (hlcF : GodementJacquet.AdicCompletionProperMeasure) (hik : GeneralLinearForms.LocalZetaFunction.CongruenceIndicatorIsTestFunction) (v : Pl k) (S T : Finset (Pl k)) (hv : v ∈ S) (hd : Disjoint S T) (M N : (Ad k)ˣ) (hM : ∀ u ∈ S, ‖pv u M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ)
    (hts : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) : ∀ u ∈ S ∪ T, PsW v T M N χ (IK v (pv v M.val)) u ∈ TsF (u.adicCompletion k) n := by
  intro u hu
  rcases Finset.mem_union.1 hu with h | h
  · rw [localTestFamily_of_notMem v T M N χ u (Finset.disjoint_left.1 hd h)]
    obtain ⟨μ₀, hμ₀⟩ := (hlcF k u).2.1
    have hne : pv u M.val ≠ 0 := by
      intro h0
      have h1 : pv u M.val * pv u (M⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact (@hik k _ _ u n μ₀ hμ₀ (pv u M.val) hne (hM u h)).1
  · rw [localTestFamily_of_mem v T M N χ _ u h (fun e => Finset.disjoint_left.1 hd hv (e ▸ h))]
    exact hts u h

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → MatrixZetaIntegrals.St_mc → GeneralLinearForms.LocalZetaFunction.SchwartzBruhatProductMajorant → GeneralLinearForms.LocalZetaFunction.SchwartzBruhatProductContinuous → GeneralLinearForms.LocalZetaFunction.AuxiliaryIntegralProperty → GeneralLinearForms.LocalZetaFunction.SchwartzBruhatProductIntegrable → GeneralLinearForms.LocalZetaFunction.ZetaIntegralEulerProduct → GeneralLinearForms.LocalZetaFunction.CongruenceIndicatorIsTestFunction → GeneralLinearForms.LocalZetaFunction.CharacterTrivialOnUnitIdeles →
    GeneralLinearForms.LocalZetaFunction.St_idx → GeneralLinearForms.LocalZetaFunction.GodementJacquetIntegralOffPlace := by
  intro hbas hln hc hlcF hmc _ _ _ hsbI hsbE hik hchP hidx k _ _ _ v n μ S T M N χ e ζ g φ ε b hn hvS htw hvec hM hB
  have hb := hbas k
  have hMc := hmc k n (S ∪ T) M g φ hn hvec
  obtain ⟨κ, hκ, hI⟩ := hidx k n T M N htw.lv
  refine ⟨κ, hκ, fun s w L hs hw hL => ?_⟩
  have hvP : v ∈ S ∪ T := Finset.mem_union_left _ hvS
  have bC : Continuous (fun x => ((b x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hB.1.continuous
  have hTs := localTestFunction_mem_testFunctions₂ hlcF hik v S T hvS htw.dj.1 M N hM χ htw.ts
  have hBc : Bc (fun y : G k n => TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) := by
    obtain ⟨C, hC⟩ := hMc.bc.2
    refine ⟨hMc.bc.1.mul (htw.ch.cont.comp GeneralLinearForms.Proofs₂.PairingPeriod.det_cont), C, fun y => ?_⟩
    rw [norm_mul, htw.ch.abs, mul_one]; exact hC y
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hwre : (n : ℝ) * n + 1 < w.re := by
    rw [hw]; simp; linarith
  have hint := (hsbI k n (S ∪ T) (PsW v T M N χ (IK v (pv v M.val))) (fun x => ((b x : ℝ) : ℂ)) 1 _ w hTs bC (b_dec ε b hB) (by simp) hBc hwre).1
  have hJ : ∀ y : G k n, AdelicProductTestFunction (S ∪ T) (PsW v T M N χ (IK v (pv v M.val))) (fun x => ((b x : ℝ) : ℂ)) (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) =
      if ∀ u ∉ S ∪ T, MatrixZetaIntegrals.Inv (gv u y) then (((b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) : ℝ) : ℂ) * ∏ u ∈ S ∪ T, PsW v T M N χ (IK v (pv v M.val)) u (mg u y)) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) else 0 := by
    intro y
    rw [productFunction_vec_eq_ite_prod]
    split_ifs <;> simp
  have h1 : ∫ y in CongruenceSetAt v n (pv v M.val), AdelicProductTestFunction (S ∪ T) (PsW v T M N χ fun _ => 1) (fun x => ((b x : ℝ) : ℂ)) (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
      ∫ y : G k n, AdelicProductTestFunction (S ∪ T) (PsW v T M N χ (IK v (pv v M.val))) (fun x => ((b x : ℝ) : ℂ)) (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar := by
    rw [← integral_indicator (measurableSet_congruenceAtPlace hb (hc k n) v _)]
    congr 1
    funext y
    rw [Set.indicator_apply, productFunction_congruenceIndicator_eq_ite hb v T (S ∪ T) hvP M N (hM v hvS) χ]
    split_ifs <;> simp
  rw [h1]
  simp only [Units.val_one, one_mul] at hint
  simp only [hJ] at hint ⊢
  have h2 := hsbE k n (S ∪ T) M g (TranslatedInnerProduct φ φ) χ e (fun y => ((b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) : ℝ) : ℂ) * ∏ u ∈ S ∪ T, PsW v T M N χ (IK v (pv v M.val)) u (mg u y)) s w L hMc htw.ch
    (fun u hu => ⟨htw.un u hu, (hvec.loc u hu).1.1, (hvec.loc u hu).2.1, (hvec.loc u hu).2.2⟩)
    (fun u hu x y => h0_inv (hc k n) (S ∪ T) _ (fun x => ((b x : ℝ) : ℂ)) u hu x y) (by nlinarith) hw hint hL
  rw [h2, step5 hb hc hchP v S T hvS htw.dj.1 M N hM (fun u hu => hvec.lev.1.2.2 u (by simpa using hu)) htw.lv χ e ζ htw.ch htw.tr htw.atv htw.un (fun x => ((b x : ℝ) : ℂ)) (TranslatedInnerProduct φ φ) w,
    hI _ (fun l _ x hx y => integrand_invariant_congruenceSubgroup hb hc hln M (fun x => ((b x : ℝ) : ℂ)) (TranslatedInnerProduct φ φ) hMc.lev w l x hx y)]
  unfold A0
  ring

end GeneralLinearForms.Proofs₂.GodementJacquetTestFunctions

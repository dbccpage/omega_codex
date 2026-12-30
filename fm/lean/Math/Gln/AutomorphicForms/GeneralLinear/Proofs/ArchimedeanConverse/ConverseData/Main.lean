import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.ConverseData.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseTheoremData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.ConverseTestMeasure (cS_spec)
open GeneralLinearForms.Proofs₂.ZetaIntegralFiniteParts (localComponent_longWeyl_mul_transposeInv invariant_comp_transposeInv)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock)
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇)

theorem main : ConverseTheoremPreliminaries.St_base → MirabolicExpansion.St_co1 → RecurrencesAndSeparation.CoefficientTranslationLinearity → GammaMultiplicativity.WhittakerOfDualFunction → GaugeUnderDiagonalSigns → WhittakerRestrictionGauge₂ → FactorisableWhittakerVectorExists → FactorisableVectorForGivenLists → ArchimedeanConverse.St_mu → St_kap → GlobalFunctionalEquationSuccRank → ConverseDataPreparation := by
  intro hb _ hcoL hd hgS hgF hfW hgfA hmu hkap hfeB k _ _ _ _ A m S u₀ a β Φ₀ h2 hA hu0 hne hU hlen hbd hAG
  have hW : InverseTransposeLongWeylRules := GeneralLinearForms.Proofs₂.LongWeylElement.main hb.mat
  obtain ⟨M, κ, w0, Θ0, hG0, hw0⟩ := hfW k A m (S.erase u₀) a β Φ₀ hA hne hU hAG
  have hgf := hgfA k A m (S.erase u₀) M a β κ hA hlen ⟨w0, Θ0, hG0, hw0⟩
  obtain ⟨μ, δ, ϖ₀, hμ, hLv, hUn, hn, hΛ, hΘ⟩ := hmu k m S u₀ M h2 hu0 hU hG0.2.2.2.2.2.1
  obtain ⟨sh, hsh, hTy, hLev, hfac⟩ := hkap k A (m + 1) (S.erase u₀) S M a β κ w0 Θ0 (Finset.erase_subset _ _) hU hbd hG0 hw0
  obtain ⟨wa, ne1, wb, eq1, eq2⟩ := hΛ _ hTy hLev
  have C := hb.cmp k (m + 1)
  have hUS : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S := ⟨hU.1, fun D hD u hu => hU.2 D hD u fun h => hu (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 h)))⟩
  refine ⟨sh, _, _, _, δ, ϖ₀, ⟨hUS, hsh, ⟨wa, ?_⟩, wb, hgf, ?_, hu0, hLv, hUn, hn, eq1, ?_⟩⟩
  · show act μ (fun g => κ (EisensteinSums.cS S g)) (uh (EisensteinSums.cS S 1)) ≠ 0
    rw [cS_one (hb.cmp k m), map_one]
    refine ne1 ?_
    show κ (EisensteinSums.cS S 1) ≠ 0
    rw [cS_one C]
    exact hG0.2.2.2.2.2.2.2.2.1
  · intro h0 φ hφ M' b κ' w hw v W' hv
    obtain ⟨Θ, ⟨r, hMG⟩, hInv, -, -, -, -, hLevΘ, hFct, -, hWC⟩ := hw
    have K := coK hb A hA S μ hμ Θ κ sh w hFct hfac hsh.dep (hcoL k (m + 1) 1 0 μ Θ hMG.1)
    have gg := hgF k m S a sh w _ _ hUS hsh (fun τ => (hWC τ).1.1) wa wb
    have e1 : (fun h : G k m => co (1 : k) 0 (act μ Θ) (uh h)) = rs (ArchimedeanConverse.WhittakerProduct₂ w sh) (fun h => act μ (fun g => κ (EisensteinSums.cS S g)) (uh (EisensteinSums.cS S h))) :=
      funext fun h => by rw [K, cS_up hb]; rfl
    have e2 : (fun h : G k m => du (co (1 : k) 0 (act μ Θ)) (uh h)) =
        rs (du (ArchimedeanConverse.WhittakerProduct₂ w sh)) (fun h => act μ (fun g => κ (EisensteinSums.cS S g)) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h)))) :=
      funext fun h => by
        show co (1 : k) 0 (act μ Θ) (wl (m + 1) * transposeInverse₃ (uh h)) = ArchimedeanConverse.WhittakerProduct₂ w sh (wl (m + 1) * transposeInverse₃ (uh h)) * _
        rw [K]
        congr 1
        exact act_eq C S μ κ fun v hv => by
          rw [(cS_spec C S _).2, if_pos hv, localComponent_longWeyl_mul_transposeInv hW, localComponent_longWeyl_mul_transposeInv hW, localComponent_upperBlock hb.mat, localComponent_upperBlock hb.mat, (cS_spec (hb.cmp k m) S h).2, if_pos hv]
    have cΦ := act_cont μ Θ hMG.1
    have iΦ := act_inv μ Θ _ hInv
    have Gd1 : GammaMultiplicativity.Gd u₀ 1 (act μ Θ) := ⟨cΦ, iΦ, (hΘ Θ hMG.1 hInv hLevΘ).1, by
      have : GammaMultiplicativity.wH 1 (act μ Θ) = _ := e1
      rw [this]; exact gg.1⟩
    have Gd2 : GammaMultiplicativity.Gd u₀ 1 (act μ Θ ∘ transposeInverse₃) := ⟨cΦ.comp (hb.unimodular₂ k (m + 1)).2.1,
      invariant_comp_transposeInv hW _ fun γ g => iΦ γ g ((hb.mat _ (m + 1)).z0 γ).2.2.2.2.1, (hΘ Θ hMG.1 hInv hLevΘ).2, by
      have e3 : GammaMultiplicativity.wH 1 (act μ Θ ∘ transposeInverse₃) = fun h => 1 * rs (du (ArchimedeanConverse.WhittakerProduct₂ w sh)) (fun h => act μ (fun g => κ (EisensteinSums.cS S g)) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h))))
          (dg (sv (Ad k) m) * h) := funext fun h => by
        show co (1 : k) 0 (act μ Θ ∘ transposeInverse₃) (uh h) = _
        rw [(hd k (m + 1) 1 _ cΦ iΦ (uh h)).1, (hd k (m + 1) 1 _ cΦ iΦ _).2, one_mul, ← e2]
        show _ = co (1 : k) 0 (act μ Θ) (wl (m + 1) * transposeInverse₃ (uh (dg (sv (Ad k) m) * h)))
        congr 1
        rw [map_mul, transposeInv_mul₆, ← mul_assoc, ← mul_assoc, sgn hb.mat]
      rw [e3]
      exact hgS k m _ (sv (Ad k) m) 1 (fun i => neg_one_pow_eq_or _ _) gg.2.2.1⟩
    obtain ⟨hc, -, -⟩ := hv.1
    obtain ⟨E, σ, hE, hs⟩ := hfeB k m (act μ Θ) v u₀ Gd1 Gd2 hc.cont hc.bdd (fun γ g _ => hc.inv γ g)
    rw [e1, e2] at hs
    exact ⟨E, σ, hE, hs⟩
  · have : ((fun h : G k m => act μ (fun g => κ (EisensteinSums.cS S g)) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h)))) ∘ transposeInverse₃) =
        fun h => act μ (fun g => κ (EisensteinSums.cS S g)) (wl (m + 1) * uh (EisensteinSums.cS S h)) := funext fun h => by
      show act μ (fun g => κ (EisensteinSums.cS S g)) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S (transposeInverse₃ h)))) = _
      rw [cS_tinv_eq_tinv_cS hb hW, (hW _ (m + 1)).2.2.2.2.1 m m.le_succ, transposeInv_transposeInv₇]
    rw [this]
    exact eq2

end GeneralLinearForms.Proofs₂.ConverseTheoremData

import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.FiniteParts
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelZetaFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇ transposeInv_inv₄ longestElement_mem_maximalCompact)
open GeneralLinearForms.Proofs₂.ZetaIntegralFiniteParts

theorem main : ConverseTheoremPreliminaries.St_base → RankinSelbergIntegrals.St_ok0 → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → GammaMultiplicativity.WhittakerOfDualFunction → GammaMultiplicativity.DualSatakeParametersInverse → ArchimedeanConverse.SphericalWhittakerFactorisation → ArchimedeanConverse.WhittakerRestrictionGauge₂ → ArchimedeanConverse.DualLocalIntegralEqIntegralOfDuals → ArchimedeanConverse.DualWhittakerType → ArchimedeanConverse.SatakeParameterCrudeBound → ArchimedeanConverse.LevelOfDualFunction → LevelCuts.ZetaIntegralLargeRealPart → LevelCuts.ZetaIntegralFiniteParts₂ := by
  intro hb hok hW hd hmir hsP hgg hzd hwt hcrd hlv hone k _ _ _ _ A m ν h0 φ hφ S M a b κ' sh a₁ b₁ hA hν hU hsh ha1 hb1 hP
  obtain ⟨cc, hcc⟩ := hcrd m
  have hbb : ∀ u ∉ S, (b u).card = m ∧ (0 : ℂ) ∉ b u := fun u hu => ⟨(hP u hu).1, fun h => ((hok.api k).nrm S b ⟨_, hP⟩ u hu).2 0 h rfl⟩
  have bd : ∀ u ∉ S, ∀ z ∈ b u, ‖z‖ ≤ q u ^ cc ∧ ‖z⁻¹‖ ≤ q u ^ cc := fun u hu => hcc k ⟨m, h0, φ, hφ⟩ u (b u) rfl (hP u hu)
  obtain ⟨ZA, za, ⟨σA, cA⟩, dA, eA, rA⟩ := hone k A m ν 1 S M a b κ' sh a₁ h0 (Or.inl rfl) hA hν hU hsh (by simpa using ha1) hbb
    ⟨cc, fun u hu z hz => (bd u hu z hz).1⟩
  obtain ⟨ZB, zb, ⟨σB, cB⟩, dB, eB, rB⟩ := hone k A m ν (-1) S M (fun u => (a u).map (·⁻¹)) (fun u => (b u).map (·⁻¹))
    (fun y => κ' (wl m * (jE (wl m))⁻¹ * transposeInverse₃ y)) (du sh) b₁ h0 (Or.inr rfl) hA hν hU (spherical_dual hb hW hmir hsP hU hsh) (by simpa using hb1)
    (fun u hu => ⟨by rw [Multiset.card_map]; exact (hbb u hu).1, fun h => by
      obtain ⟨w, hw, e⟩ := Multiset.mem_map.1 h
      rw [inv_eq_zero] at e
      exact (hbb u hu).2 (e ▸ hw)⟩)
    ⟨cc, fun u hu z hz => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      exact (bd u hu w hw).2⟩
  simp only [Int.cast_neg, Int.cast_one, neg_neg] at rA rB
  refine ⟨ZA, ZB, za, zb, _, ⟨⟨max σA σB, cA.mono fun s (hs : max σA σB < s.re) => (lt_of_le_of_lt (le_max_left σA σB) hs : σA < s.re), cB.mono fun s (hs : max σA σB < s.re) => (lt_of_le_of_lt (le_max_right σA σB) hs : σB < s.re)⟩,
    fun v W' w hv hw => ?_, fun v W' w hv hw => ?_⟩, dA, dB, fun Λ Λ' hΛ hΛ' => ?_⟩
  · obtain ⟨hc, -, -⟩ := hv.1
    have gg := hgg k m S a sh w a₁ b₁ hU hsh hw ha1 hb1
    exact rA v W' w hc.cont hc.bdd (fun γ g _ => hc.inv γ g) hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2 hw gg.1 gg.2.1
  · obtain ⟨hc, -, -⟩ := hv.1
    have gg := hgg k m S a sh w a₁ b₁ hU hsh hw ha1 hb1
    rw [dual_whittakerProduct hW] at gg
    obtain ⟨C0, hC0⟩ := hc.bdd
    obtain ⟨σ, hσ⟩ := rB (v ∘ transposeInverse₃) (fun τ => dl (W' τ)) (fun τ => dl (w τ)) (hc.cont.comp (hb.unimodular₂ k m).2.1) ⟨C0, fun g => hC0 _⟩
      (invariant_comp_transposeInv hW v hc.inv) (hlv k m M v hv.2.1) (fun u hu => hmir k m u v (b u) (hv.2.2.1 u hu) (hbb u hu).2)
      (factorisation_comp_transposeInv hb hW hd A v κ' W' hc.cont (fun γ g _ => hc.inv γ g) hv.2.2.2.1)
      (fun τ => by simpa using (hwt m (-1) (W' τ)).1 (hv.2.2.2.2 τ)) (fun τ => (hwt (m + 1) 1 (w τ)).2 (hw τ)) gg.2.2.1 gg.2.2.2
    refine ⟨σ, fun s hs => ⟨fun τ => ((hzd ℝ volume inferInstance m ν hν (w τ) (W' τ) s).2).2 ((hσ s hs).1 τ), ?_⟩⟩
    rw [dual_whittakerProduct hW, (hσ s hs).2]
    congr 1
    exact Finset.prod_congr rfl fun τ _ => ((hzd ℝ volume inferInstance m ν hν (w τ) (W' τ) s).1).symm
  · obtain ⟨s1, h1⟩ := eA Λ hΛ
    obtain ⟨s2, h2⟩ := eB Λ' hΛ'
    exact ⟨max s1 s2, fun s hs => ⟨h1 s (lt_of_le_of_lt (le_max_left _ _) hs), h2 s (lt_of_le_of_lt (le_max_right _ _) hs)⟩⟩

end GeneralLinearForms.Proofs₂.LevelZetaFunctionalEquation

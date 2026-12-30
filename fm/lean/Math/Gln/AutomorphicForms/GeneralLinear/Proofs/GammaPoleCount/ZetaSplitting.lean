import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.DualFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.RankinSelbergFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇ transposeInv_inv₄ longestElement_mem_maximalCompact)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem factorisation_comp_inverseTranspose [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (hb : St_base) (hW : InverseTransposeLongWeylRules) (hd : GammaMultiplicativity.WhittakerOfDualFunction) (A : UniformInfinitePlaces k ℝ ι) (v κ' : G k m → ℂ) (W' : ι → GL (Fin m) ℝ → ℂ)
    (hc : Continuous v) (hq : IsInvariantRationalUnipotentFromRow m v) (h : WhittakerFactorsAtInfinity A (-1) v κ' W') :
    WhittakerFactorsAtInfinity A 1 (v ∘ transposeInverse₃) (fun y => κ' (wl m * (jE (wl m))⁻¹ * transposeInverse₃ y)) (fun i => dl (W' i)) := by
  have C := hb.cmp k m
  have gf : glInfiniteComponent (wl m * (jE (wl m))⁻¹ : G k m) = 1 := by rw [map_mul, map_inv, archComponent_longWeyl hW, (C.jE _).1, mul_inv_cancel]
  have gvf : ∀ u, gv u (wl m * (jE (wl m))⁻¹ : G k m) = wl m := fun u => by rw [map_mul, map_inv, localComponent_longWeyl₂ hW, (C.jE _).2 u, inv_one, mul_one]
  obtain ⟨⟨y0, h0, hk⟩, h2⟩ := h
  refine ⟨⟨transposeInverse₃ ((wl m * (jE (wl m))⁻¹)⁻¹ * y0), ?_, ?_⟩, fun y x hy => ?_⟩
  · rw [archComponent_inverseTranspose_eq hW, map_mul, map_inv, gf, h0, inv_one, one_mul, t1]
  · show κ' (_ * transposeInverse₃ (transposeInverse₃ _)) ≠ 0
    rwa [transposeInv_transposeInv₇, mul_inv_cancel_left]
  · have e := (hd k m (1 : k) v hc hq (y * jE x)).1
    have key : wl m * transposeInverse₃ (y * jE x) = (wl m * (jE (wl m))⁻¹ * transposeInverse₃ y) * jE (wl m * transposeInverse₃ x) := by
      refine C.ext _ _ ?_ fun u => ?_
      · rw [archComponent_longWeyl_mul_invTranspose hW, map_mul, hy, one_mul, (C.jE x).1, map_mul, map_mul, gf, archComponent_inverseTranspose_eq hW, hy, t1, one_mul, one_mul, (C.jE _).1]
      · rw [localComponent_longWeyl_mul_invTranspose hW, map_mul, (C.jE x).2 u, mul_one, map_mul, map_mul, gvf, localComponent_inverseTranspose_eq hW, (C.jE _).2 u, mul_one]
    have f := h2 (wl m * (jE (wl m))⁻¹ * transposeInverse₃ y) (wl m * transposeInverse₃ x) (by rw [map_mul, gf, archComponent_inverseTranspose_eq hW, hy, t1, one_mul])
    simp only [Int.cast_neg, Int.cast_one] at f ⊢
    rw [e, key, f]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold dl
    congr 1
    exact map_longWeyl_mul_transposeInv₂ hW _ x

theorem rationalInvariant_dual (hW : InverseTransposeLongWeylRules) (v : G k m → ℂ) (hi : ∀ (γ : GL (Fin m) k) g, v (rat γ * g) = v g) : IsInvariantRationalUnipotentFromRow m (v ∘ transposeInverse₃) := fun γ g _ => by
  show v (transposeInverse₃ (rat γ * g)) = v (transposeInverse₃ g)
  have : transposeInverse₃ (rat γ : G k m) = rat (transposeInverse₃ γ) := (((hW _ m).2.2.2.2.2 _ _).2 γ).symm
  rw [transposeInv_mul₆, this, hi]

theorem finiteness_condition_zero : IsFiniteExponentialSum (0 : ℂ → ℂ) := ⟨0, Fin.elim0, Fin.elim0, fun s => by simp⟩

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → GammaMultiplicativity.WhittakerOfDualFunction → GammaMultiplicativity.DualSatakeParametersInverse → GammaMultiplicativity.GaugeIntegrableFarRight → GammaMultiplicativity.WhittakerProductIntegrable → ArchimedeanConverse.RankinSelbergEulerFactorisation → ArchimedeanConverse.EulerProductConvergesRightHalfPlane → ArchimedeanConverse.RankinSelbergUnramifiedComputation → ArchimedeanConverse.RestrictedIntegralExponentialSum → ArchimedeanConverse.RealLocalIntegralConverges → ArchimedeanConverse.SphericalWhittakerFactorisation → ArchimedeanConverse.WhittakerRestrictionGauge₂ → ArchimedeanConverse.DualLocalIntegralEqIntegralOfDuals → ArchimedeanConverse.DualWhittakerType → ArchimedeanConverse.SatakeParameterCrudeBound → ArchimedeanConverse.LevelOfDualFunction → GammaPoleCount.RankinSelbergFinitePartsExist := by
  intro hb hW hd hmir hL1 hwh heZ heC hloc hnk hcv hsP hgg hzd hwt hcrd hlv
  have hone := zone hb hL1 hwh heZ heC hloc hnk hcv
  intro k _ _ _ _ A m ν h0 φ hφ S M a b κ' sh a₁ b₁ hA hν hU hsh ha1 hb1 hbb
  by_cases hex : ∃ v W', IsFormWithFactoredWhittaker A ⟨m, h0, φ, hφ⟩ S M b κ' v W'
  swap
  · exact ⟨0, 0, 0, 0, ⟨⟨0, continuousOn_const, continuousOn_const⟩, fun v W' w hv => absurd ⟨v, W', hv⟩ hex, fun v W' w hv => absurd ⟨v, W', hv⟩ hex⟩,
      finiteness_condition_zero, finiteness_condition_zero, fun Λ Λ' _ _ => ⟨0, fun s _ => by simp⟩⟩
  obtain ⟨v0, W0, hv0⟩ := hex
  obtain ⟨cc, hcc⟩ := hcrd m
  obtain ⟨hcu, -, -⟩ := hv0.1
  have bd : ∀ u ∉ S, ∀ z ∈ b u, ‖z‖ ≤ q u ^ cc ∧ ‖z⁻¹‖ ≤ q u ^ cc := fun u hu => hcc k ⟨m, h0, v0, hcu⟩ u (b u) rfl (hv0.2.2.1 u hu)
  obtain ⟨ZA, za, ⟨σA, cA⟩, dA, eA, rA⟩ := hone k A m ν 1 S M a b κ' sh a₁ h0 (Or.inl rfl) hA hν hU hsh (by simpa using ha1) hbb
    ⟨cc, fun u hu z hz => (bd u hu z hz).1⟩
  obtain ⟨ZB, zb, ⟨σB, cB⟩, dB, eB, rB⟩ := hone k A m ν (-1) S M (fun u => (a u).map (·⁻¹)) (fun u => (b u).map (·⁻¹))
    (fun y => κ' (wl m * (jE (wl m))⁻¹ * transposeInverse₃ y)) (du sh) b₁ h0 (Or.inr rfl) hA hν hU (sphericalFunction_dual hb hW hmir hsP hU hsh) (by simpa using hb1)
    (fun u hu => ⟨by rw [Multiset.card_map]; exact (hbb u hu).1, fun h => by
      obtain ⟨w, hw, e⟩ := Multiset.mem_map.1 h
      rw [inv_eq_zero] at e
      exact (hbb u hu).2 (e ▸ hw)⟩)
    ⟨cc, fun u hu z hz => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      exact (bd u hu w hw).2⟩
  simp only [Int.cast_neg, Int.cast_one, neg_neg] at rA rB
  refine ⟨ZA, ZB, za, zb, ⟨⟨max σA σB, cA.mono fun s (hs : max σA σB < s.re) => (lt_of_le_of_lt (le_max_left σA σB) hs : σA < s.re), cB.mono fun s (hs : max σA σB < s.re) => (lt_of_le_of_lt (le_max_right σA σB) hs : σB < s.re)⟩,
    fun v W' w hv hw => ?_, fun v W' w hv hw => ?_⟩, dA, dB, fun Λ Λ' hΛ hΛ' => ?_⟩
  · obtain ⟨hc, -, -⟩ := hv.1
    have gg := hgg k m S a sh w a₁ b₁ hU hsh hw ha1 hb1
    exact rA v W' w hc.cont hc.bdd (fun γ g _ => hc.inv γ g) hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2 hw gg.1 gg.2.1
  · obtain ⟨hc, -, -⟩ := hv.1
    have gg := hgg k m S a sh w a₁ b₁ hU hsh hw ha1 hb1
    rw [dual_whittakerProduct₂ hW] at gg
    obtain ⟨C0, hC0⟩ := hc.bdd
    obtain ⟨σ, hσ⟩ := rB (v ∘ transposeInverse₃) (fun τ => dl (W' τ)) (fun τ => dl (w τ)) (hc.cont.comp (hb.unimodular₂ k m).2.1) ⟨C0, fun g => hC0 _⟩
      (rationalInvariant_dual hW v hc.inv) (hlv k m M v hv.2.1) (fun u hu => hmir k m u v (b u) (hv.2.2.1 u hu) (hbb u hu).2)
      (factorisation_comp_inverseTranspose hb hW hd A v κ' W' hc.cont (fun γ g _ => hc.inv γ g) hv.2.2.2.1)
      (fun τ => by simpa using (hwt m (-1) (W' τ)).1 (hv.2.2.2.2 τ)) (fun τ => (hwt (m + 1) 1 (w τ)).2 (hw τ)) gg.2.2.1 gg.2.2.2
    refine ⟨σ, fun s hs => ⟨fun τ => ((hzd ℝ volume inferInstance m ν hν (w τ) (W' τ) s).2).2 ((hσ s hs).1 τ), ?_⟩⟩
    rw [dual_whittakerProduct₂ hW, (hσ s hs).2]
    congr 1
    exact Finset.prod_congr rfl fun τ _ => ((hzd ℝ volume inferInstance m ν hν (w τ) (W' τ) s).1).symm
  · obtain ⟨s1, h1⟩ := eA Λ hΛ
    obtain ⟨s2, h2⟩ := eB Λ' hΛ'
    exact ⟨max s1 s2, fun s hs => ⟨h1 s (lt_of_le_of_lt (le_max_left _ _) hs), h2 s (lt_of_le_of_lt (le_max_right _ _) hs)⟩⟩

end GeneralLinearForms.Proofs₂.ZetaSplitting

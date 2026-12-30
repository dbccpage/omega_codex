import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.TwistedClasses
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.DualBaseChange
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.SumOverClasses

noncomputable section

namespace PadicSections
namespace G
namespace FiniteLevelTraceAssembly

open B PadicSections.G.CurveTraceFormula PadicSections.G.TraceFormulaParts PadicSections.G.FiniteLevelTraceDefs PadicSections.G.ConjugationTraceFormula PadicSections.G.TraceFormulaFiniteLevelParts PadicSections.G.TwistedClassTraces PadicSections.G.DualBaseChangeCongruence
  PadicSections.G.ClassSumRegrouping

theorem finiteLevelTraceFormula_of_parts : SmallStableOpenNormalSubgroups → FiniteLevelCocycleTrace → LayerTraceOrbitCount → CocycleTraceModPower → TwistedFrobeniusConjBicontinuous → GaloisGroupFreeProL → FirstPartProposition →
    PadicSections.G.TraceFormulaParts.ThirdPartProposition := by
  classical
  intro hC0 hC1 hC2 hC3 hAl hFr hA k L A _ _ _ _ _ l _ S O _ _ _ _ _ R _ _ _ _ Q ph ρ Φ hH hZf hZF T hT W gx hW c hc
  obtain ⟨hk, hCI, hF, hAc, hAlg, hl, hS, hSn, hFr0, hU, hΦ⟩ := id hH
  have := (compact_totallyDisconnected_towerGroup k L A l S).1
  have := (compact_totallyDisconnected_towerGroup k L A l S).2
  obtain ⟨α, hα, hα', hαc⟩ := hAl k L A l S Q ph hFr0
  obtain ⟨hPro, d, x, hx⟩ := hFr k L A l S hk hCI hF hAc hAlg hl hS hSn
  obtain ⟨V, hVo, hV⟩ := hU c
  obtain ⟨U, hUV, hUn, hUo, hUs⟩ := hC0 l (towerGaloisGroup₂ k L A l S) d x hPro hx α hα hα' V hVo
  have := hUn
  let K := O ⧸ Ideal.span {(l : O) ^ c}
  let M := TensorProduct O K (Module.Dual O R)
  let π := dualBaseChangeRep (A := A) ρ c
  have hπU : ∀ u ∈ U, π u = 1 := fun u hu => by
    show ((ρ u⁻¹).dualMap).baseChange K = 1
    exact dualMap_baseChange_eq_one _ _ (fun v => hV _ (V.inv_mem (hUV hu)) v)
  let Φ' : M ≃ₗ[K] M := LinearEquiv.baseChange O K _ _ (LinearEquiv.dualMap Φ.symm)
  have hΦ'eq : (Φ' : M →ₗ[K] M) = ((Φ.symm : R →ₗ[O] R).dualMap).baseChange K := rfl
  have hint : ∀ g, (Φ' : M →ₗ[K] M) * π g = π (α g) * Φ' := by
    intro g
    rw [hΦ'eq]
    show _ * ((ρ g⁻¹).dualMap).baseChange K = ((ρ (α g)⁻¹).dualMap).baseChange K * _
    exact dualMap_baseChange_comm K Φ _ _ (fun v => by rw [hΦ g⁻¹ (α g⁻¹) (hαc g⁻¹) v, map_inv])
  have hl0 : ∃ c' : ℕ, (l : K) ^ c' = 0 := ⟨c, by
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl⟩
  obtain ⟨T', hT'1, hT'2⟩ := hC3 k L A l S O R Q ph ρ Φ hH hZf hZF T hT α hαc c hc
  obtain ⟨G, iG, P, N, iP, iPm, iN, iNm, iNf, iNfi, Γ, iΓ, hΓ, ρP, ρN, ρM, σ, dp, hPicZeroTorsionFree, hT2, hσ,
    hσγ, hdp, hconj, hcent, hred, htr⟩ :=
    hC1 l (towerGaloisGroup₂ k L A l S) d x hPro hx α hα hα' U hUn hUo hUs K hl0 M π Φ' hπU
      (fun g v => by simpa using congrArg (fun f => f v) (hint g)) T' (fun z g => hT'1 z g)
  obtain ⟨hfin, -⟩ := hA k L A l S O R Q ph ρ Φ hH
  let Xf := hfin.toFinset
  obtain ⟨S', hS'⟩ := twistedClassTraces_reps Γ σ
  let n : Γ → ℕ := fun γ => (Xf.filter (fun x => TwSim α U (gx x) (dp γ))).card
  have hcard : ∀ γ : Γ, Nat.card {x : HPlace k L // x ∉ S ∧ phFix ph x ∧ TwSim α U (gx x) (dp γ)}
      = n γ := fun γ => by
    show _ = (Xf.filter (fun x => TwSim α U (gx x) (dp γ))).card
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
      simp [Xf, Set.Finite.mem_toFinset, Finset.mem_filter, and_assoc]))
  refine ⟨ℤ_[l], inferInstance, inferInstance, inferInstance, inferInstance, G, iG, P, N, M, iP,
    iPm, iN, iNm, iNf, iNfi, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Γ, iΓ, hΓ, ρP, ρN, ρM, σ, n, S', hPicZeroTorsionFree, hT2, ?_, hS', ?_, ?_, ?_⟩
  · intro γ
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    simp only [map_mul, map_sub, map_one, map_natCast]
    rw [hred γ m, hcent γ, ← hcard γ]
    exact hC2 k L A l S Q ph hk hCI hF hAc hAlg hl hS hSn hFr0 α hα' hαc U hUn hUo hUs W gx hW
      (dp γ) m
  · rw [hσ, hΦ'eq, trace_baseChange_dual, Ideal.Quotient.algebraMap_eq]
  · rw [htr, hT'2]
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
    refine sum_card_filter_mul_eq_sum Xf S' (fun x s => TwSim α U (gx x) (dp s)) _ _ ?_ ?_
    · intro y _ s _ hys
      rw [hσγ s, twistedClassTraces_trace π α U _ hπU hint hys, hΦ'eq]
      show LinearMap.trace K M (((ρ (gx y)⁻¹).dualMap).baseChange K * _) = _
      rw [← LinearMap.baseChange_mul, trace_baseChange_dual, Ideal.Quotient.algebraMap_eq]
      rfl
    · intro y _
      obtain ⟨γ, hγ⟩ := hdp.2 (gx y : towerGaloisGroup₂ k L A l S ⧸ U)
      have h0 : TwSim α U (gx y) (dp γ) := ⟨1, by simpa using QuotientGroup.eq.mp hγ⟩
      obtain ⟨s0, ⟨hs0, hδ⟩, huniq⟩ := hS' γ
      refine ⟨s0, ⟨hs0, twistedClassTraces_trans α U h0 ((hconj γ s0).mp hδ)⟩, fun s hs => ?_⟩
      exact huniq s ⟨hs.1, (hconj γ s).mpr (twistedClassTraces_trans α U (twistedClassTraces_symm α U h0) hs.2)⟩

end FiniteLevelTraceAssembly
end G
end PadicSections

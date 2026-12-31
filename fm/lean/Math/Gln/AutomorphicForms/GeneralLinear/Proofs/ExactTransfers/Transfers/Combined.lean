import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Transfers.SatakeSystem
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_c16
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ExactTransfers

open GeneralLinearForms.Proofs₂.ExactTransfers_c16_a

theorem main : AdelicAnalysis.AdelesLocallyCompact → NumberFieldPlaces.St_up → GodementJacquet.St_fib → RecurrencesAndSeparation.St_fs → WhittakerRays.St_sph → WhittakerRays.St_half → RankinSelbergIntegrals.St_herm → SphericalZetaIntegral.UnramifiedEigenformOrderedSatake → ExactTransfers.St_rep → ExactTransfers.WeakInductionLocalParameters → ExactTransfers.WeakLiftLocalParameters → ExactTransfers.St_fin → ExactTransfers.IsobaricParameterRules → ExactTransfers.InductionInfinitesimalCharacters → ExactTransfers.BaseChangeInfinitesimalCharacters → ExactTransfers.WeakTransfersAreExact := by
  intro adl up fib fs sph half herm sphX rep c1F c6F fin hl hlI hlR k K _ _ _ _ _ hi
  have := adl k
  refine ⟨fun f => ?_, fun hp ha hw f => ?_⟩
  · obtain ⟨g, gn, gE, gS, gI⟩ := rep K f
    obtain ⟨γ, hγ⟩ := sys g gE
    have hf : {w | ¬ Sat w g.φ (γ w)}.Finite := hγ
    obtain ⟨Y, hY⟩ := hi g hf.toFinset γ fun w hw => not_not.1 fun h => hw (hf.mem_toFinset.2 h)
    obtain ⟨yU, yR, yF⟩ := c1F k K g Y ⟨γ, hγ, hY⟩
    obtain ⟨S, sR, sU, sS, sI⟩ := fin k Y (WhittakerExponentBound.ind K γ) yU hY
    obtain ⟨L, hL, eL⟩ := (hl K).2.2.2.1 g γ hγ
    refine ⟨S, by rw [sR, yR, gn], sU, fun v b hb => ?_, fun τ l hl' => ?_⟩
    · refine sS v _ (yF v b fun w hw => ⟨(hb w hw).1, gS w _ (hb w hw).2⟩) fun z hz => ?_
      obtain ⟨T, hT, -, -, e⟩ := fib k K v
      have hz' : z ∈ GodementJacquet.ind k b v := hz
      rw [e b] at hz'
      obtain ⟨w, hw, hz'⟩ := Multiset.mem_sum.1 hz'
      obtain ⟨y, hy, hz'⟩ := Multiset.mem_bind.1 hz'
      have hv := (hT w).1 hw
      rw [← hv, ← ht_pow up w z, (mem_nthRoots ((up k K).2.2 w).1).1 hz']
      exact hts adl sph half herm w g gE _ (gS w _ (hb w hv).2) y hy
    · have h := sI _ (hlI k K hi γ L hL) τ
      rwa [← Finset.sum_congr rfl fun τ' hτ' => eL τ' (l τ') ((gI τ').2 _ (hl' τ' (Finset.mem_filter.1 hτ').2))] at h
  · obtain ⟨g, gn, gE, gS, gI⟩ := rep k f
    have und : Tendsto (fun w : Pl K => w.under (𝓞 k)) cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton fun v => (fs k K v).1
    obtain ⟨γ, hγ⟩ := sys g gE
    obtain ⟨D, hD⟩ := hw g gE
    have h1 : ∀ᶠ w : Pl K in cofinite, Sat (w.under (𝓞 k)) g.φ (γ (w.under (𝓞 k))) ∧ D.HasIsobaricSatakeParameters w (SatakeSystemBackground.res K γ w) := by
      filter_upwards [hD, und.eventually hγ] with w h h' using ⟨h', h _ h'⟩
    obtain ⟨dU, dR, dF⟩ := c6F k K g D hp hi gE (h1.mono fun w h => ⟨_, h.1, h.2⟩)
    obtain ⟨S, sR, sU, sS, sI⟩ := fin K D (SatakeSystemBackground.res K γ) dU (h1.mono fun w h => h.2)
    obtain ⟨L, hL, eL⟩ := (hl k).2.2.2.1 g γ hγ
    obtain ⟨L', hL', eL'⟩ := hlR k K hw γ L hL
    refine ⟨S, by rw [sR, dR, gn], sU, fun w a h => ?_, fun τ l h => ?_⟩
    · obtain ⟨α, hα, rfl⟩ := sphX k _ g a gE (gS _ _ h)
      refine sS w _ (dF w α hα) fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      rw [ht_pow up w y]
      exact hts adl sph half herm _ g gE _ (gS _ _ h) y hy
    · rw [eL _ l ((gI _).2 l h), ← eL' hp ha hi τ]
      exact sI L' hL' τ

end GeneralLinearForms.Proofs₂.ExactTransfers_c16

import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzMeasureUniqueness

theorem eq_of_far {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ᶠ s in ArtinAllFieldsProofs.Z.far, F s = G s) : F = G := by
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.1 (Filter.eventually_comap.1 h)
  have hev : F =ᶠ[𝓝 ((r : ℂ) + 1)] G := by
    have hopen : IsOpen {s : ℂ | r < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : ((r : ℂ) + 1) ∈ {s : ℂ | r < s.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact hr s.re (le_of_lt hs) s rfl
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hF.analyticAt z)
    (fun z _ => hG.analyticAt z) hev

end ArtinAllFieldsLemmas.KatzMeasureUniqueness

open ArtinAllFieldsLemmas.KatzMeasureUniqueness in
theorem ArtinAllFieldsProofs.Z.U.headUniqueJoin_holds : ArtinAllFieldsProofs.Z.U.HeadUniqueJoin := by
  unfold ArtinAllFieldsProofs.Z.U.HeadUniqueJoin
  intro hd p _ ι E _ _ ιE hs K _ _ _ S hS Θ Θ' h h'
  refine hd p ι E ιE hs K S hS Θ Θ' (fun χ k hc hk => ?_)
  obtain ⟨F, hF, hFb, hv⟩ := h χ k hc hk
  obtain ⟨G, hG, hGb, hv'⟩ := h' χ k hc hk
  have hFG : F = G := eq_of_far hF hG (by
    filter_upwards [hFb, hGb] with s h1 h2
    rw [h1, h2])
  rw [hv, hv', hFG]

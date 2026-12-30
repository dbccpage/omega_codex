import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.FixedPlaceConductor
import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.Continuation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

section CodiscreteVanishing

theorem zero_of_open {h : ℂ → ℂ} (hm : MeromorphicOn h Set.univ) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (h0 : Set.EqOn h 0 U) : h =ᶠ[codiscrete ℂ] 0 := by
  obtain ⟨z, hz⟩ := hne
  have htop : meromorphicOrderAt h z = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hz)] with y hy
    exact h0 hy
  have hall : ∀ u ∈ (Set.univ : Set ℂ), meromorphicOrderAt h u = ⊤ := by
    by_contra hc
    push Not at hc
    obtain ⟨u, -, hu⟩ := hc
    have := (hm.exists_meromorphicOrderAt_ne_top_iff_forall isConnected_univ).1 ⟨⟨u, Set.mem_univ _⟩, hu⟩
      ⟨z, Set.mem_univ _⟩
    exact this htop
  rw [EventuallyEq]
  change ∀ᶠ x in codiscreteWithin Set.univ, h x = (0 : ℂ → ℂ) x
  rw [Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  intro x _
  have := (meromorphicOrderAt_eq_top_iff).1 (hall x (Set.mem_univ _))
  filter_upwards [this] with y hy
  simp [hy]

theorem eventually_codiscrete_ne_zero_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, f s ≠ 0 := by
  have hm : MeromorphicOn f Set.univ := fun x _ => (hf.analyticAt x).meromorphicAt
  have hz' : meromorphicOrderAt f z ≠ ⊤ := by
    rw [Ne, meromorphicOrderAt_eq_top_iff]
    intro h
    have hc : ContinuousAt f z := hf.continuous.continuousAt
    have : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto f (𝓝[≠] z) (𝓝 0) := tendsto_const_nhds.congr' (h.mono fun y hy => hy.symm)
    exact hz (tendsto_nhds_unique this h2)
  have hall := (hm.exists_meromorphicOrderAt_ne_top_iff_forall_mem isConnected_univ).1 ⟨z, Set.mem_univ _, hz'⟩
  exact MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero hm hall

theorem eventually_codiscrete_comp_homeomorph (e : ℂ ≃ₜ ℂ) {P : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, P s) :
    ∀ᶠ u in codiscrete ℂ, P (e u) := by
  change ∀ᶠ s in codiscreteWithin Set.univ, P s at h
  change ∀ᶠ u in codiscreteWithin Set.univ, P (e u)
  rw [Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE] at h ⊢
  intro x _
  have h1 := h (e x) (Set.mem_univ _)
  have ht : Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((e.continuous.tendsto x).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun h' => hy (e.injective h')
  have := ht h1
  filter_upwards [this] with y hy
  simpa using hy
end CodiscreteVanishing
end ArtinGaloisProofs.TensorFunctionalEquation

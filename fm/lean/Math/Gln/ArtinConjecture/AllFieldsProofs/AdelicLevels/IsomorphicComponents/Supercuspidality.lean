import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeMultiplicity.DescentOfConstituents
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.IsoLocalComponents

theorem smooth_of_iso {H : Type} [Group H] [TopologicalSpace H] {σ σ' : AutomorphicComparison.Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ')
    (hs : SymplecticTransfer.Smooth σ.π) : SymplecticTransfer.Smooth σ'.π := by
  obtain ⟨e, he⟩ := h
  intro ξ
  have hset : {g : H | (σ'.π g) ξ = ξ} = {g | (σ.π g) (e.symm ξ) = e.symm ξ} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hg
      apply e.injective
      rw [he, LinearEquiv.apply_symm_apply, hg]
    · intro hg
      have h2 := congrArg e hg
      rwa [he, LinearEquiv.apply_symm_apply] at h2
  rw [hset]
  exact hs _

theorem irreducible_of_iso {H : Type} [Group H] {σ σ' : AutomorphicComparison.Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ')
    (hs : SymplecticTransfer.Irred σ.π) : SymplecticTransfer.Irred σ'.π := by
  obtain ⟨e, he⟩ := h
  obtain ⟨hnt, hW⟩ := hs
  refine ⟨e.injective.nontrivial, ?_⟩
  intro W' hW'
  rcases hW (W'.comap (e : σ.Y →ₗ[ℂ] σ'.Y)) (fun g ξ hξ => by
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at hξ ⊢
      rw [he]
      exact hW' g _ hξ) with h0 | h1
  · left
    rw [eq_bot_iff]
    intro x hx
    have hm : e.symm x ∈ W'.comap (e : σ.Y →ₗ[ℂ] σ'.Y) := by
      simpa only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hx
    rw [h0, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact (LinearEquiv.map_eq_zero_iff e.symm).1 hm
  · right
    rw [eq_top_iff]
    intro x _
    have hm : e.symm x ∈ W'.comap (e : σ.Y →ₗ[ℂ] σ'.Y) := by
      rw [h1]
      exact Submodule.mem_top
    simpa only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hm

theorem supercuspidal_of_iso {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {ι : Type} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {σ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ')
    (hs : AutomorphicRepresentationsGL.SCusp σ) : AutomorphicRepresentationsGL.SCusp σ' := by
  obtain ⟨e, he⟩ := h
  intro c hc y
  have h1 := hs c hc (e.symm y)
  have h2 := Submodule.mem_map_of_mem (f := (e : σ.Y →ₗ[ℂ] σ'.Y)) h1
  rw [Submodule.map_span] at h2
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨x, ⟨u, hu, y', rfl⟩, rfl⟩
  exact ⟨u, hu, e y', by show e ((σ.π u) y' - y') = _; rw [map_sub, he]⟩

theorem sc_of_iso₂ {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {n : ℕ}
    {σ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') (hs : AutomorphicRepresentationsGL.SC σ) : AutomorphicRepresentationsGL.SC σ' :=
  ⟨hs.1, ⟨smooth_of_iso h hs.2.1.1, irreducible_of_iso h hs.2.1.2⟩, supercuspidal_of_iso h hs.2.2⟩

end ArtinAllFieldsProofs.IsoLocalComponents

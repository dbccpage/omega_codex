import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.OrderedSubdivision

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.OrderedFanTransport
open ArtinGalois.OpenConeFanExistence ArtinGalois.OrderedFanSubdivision

section
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (ϕ : E ≃L[ℝ] E')

def conjugatedAction₅ {G : Type} [Group G] (act : G →* (E ≃L[ℝ] E)) : G →* (E' ≃L[ℝ] E') where
  toFun γ := (ϕ.symm.trans (act γ)).trans ϕ
  map_one' := by
    ext x
    show ϕ (act 1 (ϕ.symm x)) = x
    rw [map_one]
    exact ϕ.apply_symm_apply x
  map_mul' γ δ := by
    ext x
    show ϕ (act (γ * δ) (ϕ.symm x)) = ϕ (act γ (ϕ.symm (ϕ (act δ (ϕ.symm x)))))
    rw [ϕ.symm_apply_apply, map_mul]
    rfl

theorem conjugated_action_apply {G : Type} [Group G] (act : G →* (E ≃L[ℝ] E)) (γ : G) (x : E') :
    conjugatedAction₅ ϕ act γ x = ϕ (act γ (ϕ.symm x)) := rfl

theorem openConeOfTuple_map {n : ℕ} (s : Fin n → E) : openConeOfTuple (fun i => ϕ (s i)) = ϕ.symm ⁻¹' openConeOfTuple s := by
  ext y
  simp only [openConeOfTuple, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp [map_sum, map_smul]⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [← ϕ.apply_symm_apply y, h]
    simp [map_sum, map_smul]

theorem closure_openConeOfTuple_map {n : ℕ} (s : Fin n → E) :
    closure (openConeOfTuple (fun i => ϕ (s i))) = ϕ.symm ⁻¹' closure (openConeOfTuple s) := by
  rw [openConeOfTuple_map, ϕ.symm.preimage_closure]

theorem fc_comp_map {n : ℕ} (e : n = n - 1 + 1) (s : Fin n → E) (k : Fin (n - 1 + 1)) :
    fc e (fun i => ϕ (s i)) k = fun a => ϕ (fc e s k a) := rfl

theorem openConeOfTuple_pull {Ω : Set E} (h : IsOpenPointedConvexCone Ω) : IsOpenPointedConvexCone (ϕ.symm ⁻¹' Ω) := by
  obtain ⟨h1, h2, ⟨x, hx⟩, h4, h5, h6⟩ := h
  refine ⟨h1.preimage ϕ.symm.continuous, h2.linear_preimage ((ϕ.symm : E' →L[ℝ] E) : E' →ₗ[ℝ] E),
    ⟨ϕ x, by simpa using hx⟩, by simpa using h4, ?_, ?_⟩
  · intro y hy t ht
    show ϕ.symm (t • y) ∈ Ω
    rw [map_smul]
    exact h5 _ hy t ht
  · intro y hy hy'
    rw [← ϕ.symm.preimage_closure] at hy hy'
    have := h6 _ hy (by simpa using hy')
    simpa using this

theorem rays_pull {G : Type} [Group G] {act : G →* (E ≃L[ℝ] E)} {Ω : Set E} (h : RaysProper act Ω) :
    RaysProper (conjugatedAction₅ ϕ act) (ϕ.symm ⁻¹' Ω) := by
  refine ⟨fun γ x hx => by simpa [conjugated_action_apply] using h.1 γ _ hx, ?_⟩
  intro C hC hCc
  apply (h.2 (ϕ.symm '' C) (by rintro _ ⟨x, hx, rfl⟩; exact hC hx) (hCc.image ϕ.symm.continuous)).subset
  rintro γ ⟨x, hx, y, hy, t, ht, hxy⟩
  refine ⟨ϕ.symm x, ⟨x, hx, rfl⟩, ϕ.symm y, ⟨y, hy, rfl⟩, t, ht, ?_⟩
  have := congrArg ϕ.symm hxy
  simpa [conjugated_action_apply] using this

theorem adm_pull {G : Type} [Group G] {act : G →* (E ≃L[ℝ] E)} {Ω : Set E} {𝒱 : Set (Set E)}
    (h : Adm act Ω 𝒱) : Adm (conjugatedAction₅ ϕ act) (ϕ.symm ⁻¹' Ω) ((fun V => ϕ.symm ⁻¹' V) '' 𝒱) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    obtain ⟨o, sub, sm⟩ := h1 V hV
    refine ⟨o.preimage ϕ.symm.continuous, fun x hx => sub hx, fun x hx t ht => ?_⟩
    show ϕ.symm (t • x) ∈ V
    rw [map_smul]
    exact sm _ hx t ht
  · rintro γ _ ⟨V, hV, rfl⟩
    refine ⟨(act γ) '' V, h2 γ V hV, ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_image, conjugated_action_apply]
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨ϕ x, by simpa using hx, ?_⟩
      rw [ϕ.symm_apply_apply, hxy, ϕ.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ϕ.symm x, hx, by simp⟩
  · intro x hx
    obtain ⟨V, hV, hxV⟩ := h3 hx
    exact ⟨_, ⟨V, hV, rfl⟩, hxV⟩

theorem good_pull {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) (Ω : Set E) {G : Type} [Group G]
    (act : G →* (E ≃L[ℝ] E)) (𝒱 : Set (Set E)) (S' : Set (Fin n → E'))
    (h : Good (b0.map ϕ.toLinearEquiv) (ϕ.symm ⁻¹' Ω) (conjugatedAction₅ ϕ act) ((fun V => ϕ.symm ⁻¹' V) '' 𝒱) S') :
    Good b0 Ω act 𝒱 {s | (fun i => ϕ (s i)) ∈ S'} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hdet : ∀ s : Fin n → E, (b0.map ϕ.toLinearEquiv).det (fun i => ϕ (s i)) = b0.det s := by
    intro s
    rw [Module.Basis.det_map]
    congr 1
    funext i
    simp
  have hback : ∀ s' : Fin n → E', (fun i => ϕ ((fun j => ϕ.symm (s' j)) i)) = s' := by
    intro s'
    funext i
    simp
  have hinj : ∀ s t : Fin n → E, (fun i => ϕ (s i)) = (fun i => ϕ (t i)) → s = t := by
    intro s t h
    funext i
    exact ϕ.injective (congrFun h i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ s hs
    have := h1 γ _ hs
    simpa [conjugated_action_apply] using this
  · intro s hs
    obtain ⟨hd, hΩ, V', hV', hV⟩ := h2 _ hs
    obtain ⟨V, hV𝒱, rfl⟩ := hV'
    refine ⟨by rwa [hdet] at hd, fun i => by simpa using hΩ i, V, hV𝒱, fun i => by simpa using hV i⟩
  · intro y hy
    obtain ⟨s', hs', hy'⟩ := h3 (ϕ y) (by simpa using hy)
    refine ⟨fun j => ϕ.symm (s' j), by rw [Set.mem_ofPred_eq, hback]; exact hs', ?_⟩
    rw [← hback s', closure_openConeOfTuple_map] at hy'
    simpa using hy'
  · intro s hs t ht ⟨y, hy1, hy2⟩
    apply hinj
    refine h4 _ hs _ ht ⟨ϕ y, ?_, ?_⟩
    · rw [openConeOfTuple_map]; simpa using hy1
    · rw [openConeOfTuple_map]; simpa using hy2
  · intro y hy
    obtain ⟨V', hV', hfin⟩ := h5 (ϕ y) (by simpa using hy)
    refine ⟨ϕ ⁻¹' V', ϕ.continuous.continuousAt.preimage_mem_nhds hV', ?_⟩
    refine (hfin.preimage (f := fun s : Fin n → E => fun i => ϕ (s i)) ?_).subset ?_
    · intro s _ t _ hst
      exact hinj s t hst
    · rintro s ⟨hs, z, hz1, hz2⟩
      refine ⟨hs, ϕ z, ?_, hz2⟩
      rw [closure_openConeOfTuple_map]
      simpa using hz1
  · intro e hn s hs k
    obtain ⟨s', hs', hne, hfc, hdt, huniq⟩ := h6 e hn _ hs k
    refine ⟨fun j => ϕ.symm (s' j), by rw [Set.mem_ofPred_eq, hback]; exact hs', ?_, ?_, ?_, ?_⟩
    · intro heq
      apply hne
      rw [← hback s', heq]
    · funext a
      have := congrFun hfc a
      simp only [fc] at this ⊢
      rw [this]
      simp
    · rw [← hdet, ← hdet, hback]
      exact hdt
    · intro t ht k'' hk
      have hk' : fc e (fun i => ϕ (t i)) k'' = fc e (fun i => ϕ (s i)) k := by
        rw [fc_comp_map, fc_comp_map, hk]
      rcases huniq _ ht k'' hk' with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨hinj _ _ h, h'⟩
      · refine Or.inr ⟨?_, h'⟩
        apply hinj
        rw [hback, h]

end

end ArtinGaloisProofs.OrderedFanTransport

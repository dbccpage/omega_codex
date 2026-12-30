import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.LimitFan

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanDerivedSubdivision
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Set E} {𝒜 : Set (Finset E)} {G : Type} [Group G]

theorem avg_image (e : E ≃L[ℝ] E) (τ : Finset E) : avg (τ.image e) = e (avg τ) := by
  unfold avg
  rw [Finset.card_image_of_injective _ e.injective,
    Finset.sum_image (fun u _ v _ h => e.injective h), map_smul, map_sum]

theorem cl_fixed {A : Finset E} {x : E} (e : E ≃L[ℝ] E) (h : ∀ v ∈ A, e v = v) (hx : MemClosedCone A x) :
    e x = x := by
  obtain ⟨a, -, rfl⟩ := hx
  rw [map_sum]
  exact Finset.sum_congr rfl fun v hv => by rw [map_smul, h v hv]

theorem S_image (e : E ≃L[ℝ] E) (σ : Finset E) (l : List (Finset E)) :
    (S avg σ l).image e = S avg (σ.image e) (l.map (fun d => d.image e)) := by
  unfold S
  rw [Finset.image_union]
  congr 1
  ext v
  simp [avg_image]

section
variable (act : G →* (E ≃L[ℝ] E)) (n : E → ℕ)
  (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (hI : ∀ γ, ∀ A ∈ 𝒜, A.image (act γ) ∈ 𝒜)
  (hn : ∀ γ v, n (act γ v) = n v)
include hΩ hA hI

theorem cr_image_act {s : ℕ} {ρ : Finset E} (hρ : ρ ∈ K 𝒜 n s) (γ : G) :
    cr 𝒜 (ρ.image (act γ)) = (cr 𝒜 ρ).image (act γ) := by
  obtain ⟨m, -, hp⟩ := (stage hΩ hA n s).2 ρ hρ
  have h1 := hp _ (avg_pos ((stage hΩ hA n s).1.ne ρ hρ))
  unfold cr
  rw [avg_image]
  exact carrier_eq_of_pos hΩ hA (hI γ _ m) (map_pos _ h1)

include hn

theorem up_image {s : ℕ} {ρ : Finset E} (hρ : ρ ∈ K 𝒜 n s) (γ : G) :
    Up 𝒜 n s (ρ.image (act γ)) ↔ Up 𝒜 n s ρ := by
  unfold Up
  rw [cr_image_act act n hΩ hA hI hρ]
  constructor
  · rintro ⟨v, hv, hnv⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨u, hu, by rwa [hn] at hnv⟩
  · rintro ⟨u, hu, hnu⟩
    exact ⟨act γ u, Finset.mem_image_of_mem _ hu, by rwa [hn]⟩

theorem K_image : ∀ (s : ℕ) (γ : G) (ρ : Finset E), ρ ∈ K 𝒜 n s → ρ.image (act γ) ∈ K 𝒜 n s := by
  intro s
  induction s with
  | zero => exact fun γ ρ hρ => hI γ ρ hρ
  | succ s ih =>
    rintro γ _ ⟨hne, σ, l, h, rfl⟩
    refine ⟨hne.image _, σ.image (act γ), l.map (fun d => d.image (act γ)), ⟨?_, ?_, ?_, ?_⟩,
      S_image _ σ l⟩
    · rcases h.base with rfl | ⟨hσ, hn'⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨ih γ σ hσ, fun hU => hn' ((up_image act n hΩ hA hI hn hσ γ).1 hU)⟩
    · exact List.pairwise_map.2 (h.chain.imp fun hlt =>
        (Finset.image_ssubset_image (act γ).injective).2 hlt)
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      exact ⟨ih γ d (h.mem d hd).1, (up_image act n hΩ hA hI hn (h.mem d hd).1 γ).2 (h.mem d hd).2⟩
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      exact Finset.image_subset_image (h.sub d hd)

theorem depthMax_image (H : Finset E) (γ : G) : MaxOverSimplex n (H.image (act γ)) = MaxOverSimplex n H := by
  unfold MaxOverSimplex
  rw [Finset.sup_image]
  congr 1
  funext v
  exact hn γ v

theorem lim_image (γ : G) {ρ : Finset E} (hρ : ρ ∈ Lim 𝒜 n) : ρ.image (act γ) ∈ Lim 𝒜 n := by
  show _ ∈ K 𝒜 n _
  rw [cr_image_act act n hΩ hA hI hρ, depthMax_image act n hΩ hA hI hn]
  exact K_image act n hΩ hA hI hn _ γ ρ hρ

end

theorem lim_regular (act : G →* (E ≃L[ℝ] E)) (n : E → ℕ) (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜)
    (hI : ∀ γ, ∀ A ∈ 𝒜, A.image (act γ) ∈ 𝒜)
    (hR : ∀ γ, ∀ A ∈ 𝒜, A.image (act γ) = A → ∀ v ∈ A, act γ v = v)
    (γ : G) {ρ : Finset E} (hρ : ρ ∈ Lim 𝒜 n) (he : ρ.image (act γ) = ρ) :
    ∀ v ∈ ρ, act γ v = v := by
  have e := cr_image_act act n hΩ hA hI hρ γ
  rw [he] at e
  obtain ⟨m, hh, -⟩ := (stage hΩ hA n _).2 ρ hρ
  have hfix := hR γ _ m e.symm
  exact fun v hv => cl_fixed _ hfix (hull_cl (hh v hv))

end ArtinGaloisProofs.FanDerivedSubdivision

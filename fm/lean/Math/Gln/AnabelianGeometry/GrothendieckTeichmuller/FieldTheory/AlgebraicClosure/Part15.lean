import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem exists_embedding_pt_eq_inc_half (j : Qb →+* ℂ) (b : PuncturedLine a01) (hb : b.1 = 1 / 2) :
    ∃ a : Option (Fin 2) ↪ Qb, ∀ ι : Qb →+* ℂ, pt ι a = inc a01 b := by
  have h : ∀ (ι : Qb →+* ℂ), ι ∘ (fun o : Option (Fin 2) => o.elim (1 / 2 : Qb) ![0, 1]) =
      fun o : Option (Fin 2) => o.elim b.1 a01.1 := by
    intro ι
    funext o
    rcases o with _ | i
    · change ι (1 / 2) = b.1
      rw [hb, map_div₀, map_one, map_ofNat]
    · fin_cases i
      · exact map_zero ι
      · exact map_one ι
  refine ⟨⟨fun o => o.elim (1 / 2 : Qb) ![0, 1], Function.Injective.of_comp (f := j) ?_⟩,
    fun ι => ?_⟩
  · rw [h]; exact elim_inj a01 b
  · exact congrArg mk (Subtype.ext (h ι))

private theorem range_zero_one_eq_ringEquiv_image (τ : ℂ ≃+* ℂ) : Set.range a01.1 = τ '' Set.range a01.1 := by
  rw [← Set.range_comp]
  congr 1
  funext i
  fin_cases i
  · exact (map_zero τ).symm
  · exact (map_one τ).symm

theorem joinImplication_holds : joinImplication := by
  intro hFreeFundamentalGroup hHM hEXT hL1 hTRU hJ1 hJ2 hJ4 j
  obtain ⟨π, b, γ, δ, hk, hs⟩ := hJ1 j
  refine ⟨π, hJ4 j π b γ δ hk hs, fun σ B E e hp ht hr => ?_⟩
  have := hEXT.2
  obtain ⟨τ, hτ⟩ := hEXT.1 Qb j (tw j σ)
  obtain ⟨t, F, hF⟩ := (hL1 τ).1 _ _ (Set.finite_range a01.1) (range_zero_one_eq_ringEquiv_image τ)
  refine hJ2 j π b γ δ σ τ t F e hk hs hτ hF ?_
  obtain ⟨c, hc, hE⟩ := hTRU j (tw j σ) B E τ t F b hp ht hτ hF hk.1.1
  obtain ⟨a, ha⟩ := exists_embedding_pt_eq_inc_half j b hk.1.1
  have hcl := hp.cl _ a
  rw [ha, ha] at hcl
  obtain ⟨d, hd, hB⟩ := hcl
  obtain ⟨n, hn, hT⟩ := hr b γ δ hk.1
  obtain ⟨k, hki⟩ : ∃ k : C(M (Option (Fin 2)), PuncturedLine a01), ∀ z, k (inc a01 z) = z :=
    ⟨⟨_, (IsHomeomorph.homeomorph _ hHM).symm.continuous⟩,
      fun z => (IsHomeomorph.homeomorph _ hHM).symm_apply_apply z⟩
  have hg : ∀ g, profinitePathMap k (profinitePathMap (inc a01) g) = g := fun g => by
    rw [← profinitePathMap_comp, show k.comp (inc a01) = ContinuousMap.id _ from ContinuousMap.ext hki,
      gmap_id_apply]
  have hm := P.map k (P.mul hd (mem_Pi.1 hn))
  rw [hki] at hm
  refine ⟨c⁻¹ * profinitePathMap k (d * n), P.mul (P.inv hc) hm, fun w => ?_⟩
  have hw := (hFreeFundamentalGroup.2 b γ δ hk.1).mapsTo (Set.mem_univ w)
  have h1 := hE _ hw
  rw [hB _ (mem_Pi.2 (P.map _ hw)), hT] at h1
  have h2 := congrArg (profinitePathMap k) h1
  simp only [map_mul, map_inv, hg] at h2
  rw [map_mul]
  calc _ = c⁻¹ * (c * F (ev (cls γ) (cls δ) w) * c⁻¹) * c := by group
    _ = _ := by rw [← h2]; group

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

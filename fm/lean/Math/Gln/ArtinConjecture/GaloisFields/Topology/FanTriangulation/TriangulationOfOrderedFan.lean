import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.OrbitLemmas
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FineTriangulationFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan

theorem orbitSimplexSelection_holds : OrbitSimplexSelection := by
  intro K _ _ N X o c' ε T _ _ hT
  obtain ⟨hinv, hfine, hor, hcov, hdisj, hlf, hface, F, hFT, hF⟩ := hT
  obtain ⟨R, hRF, h1, h2⟩ := reps X F
  have hsub : orb X R ⊆ T := by
    rintro σ ⟨g, ρ, hρ, rfl⟩; exact hinv g ρ (hFT (hRF hρ))
  have hmeet : ∀ σ ∈ T, MeetsT X c' σ → σ ∈ orb X R := by
    intro σ hσ hm
    obtain ⟨g, a, ha, rfl⟩ := hF σ hσ hm
    obtain ⟨h, ρ, hρ, rfl⟩ := h2 a ha
    exact ⟨g * h, ρ, hρ, (tr_mul X g h ρ).symm⟩
  refine ⟨R, ⟨h1, fun ρ hρ => ⟨(hfine ρ (hFT (hRF hρ))).1, (hfine ρ (hFT (hRF hρ))).2.1⟩,
    fun ρ hρ => hor ρ (hFT (hRF hρ)), ?_, ?_, ?_⟩, fun σ hσ => hfine σ (hsub hσ)⟩
  · intro z hz
    exact (hlf z hz).subset fun σ ⟨hσ, hl, ht⟩ => ⟨hsub hσ, subset_closure hl, ht⟩
  · rw [ae_iff]
    refine measure_mono_null ?_ (null_bad X o (orb X R) (orb_countable X R) fun σ hσ => hor σ (hsub hσ))
    intro z hz
    have hz' : ¬ (z.1 ∈ X.cone → ¬ X.Short c' z → (covers X (orb X R) z).ncard = 1) := hz
    obtain ⟨hc, hz2⟩ := Classical.not_imp.1 hz'
    obtain ⟨hs, hn⟩ := Classical.not_imp.1 hz2
    obtain ⟨σ, hσ, hcl, ht⟩ := hcov z hc hs
    have hM := meets_of_closure X o c' (hor σ hσ) (hfine σ hσ).2.1 hc hcl ht hs
    refine ⟨σ, hmeet σ hσ hM, ⟨hcl, fun hl => hn ?_⟩, ht⟩
    rw [Set.ncard_eq_one]
    refine ⟨σ, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hmeet σ hσ hM, hl, ht⟩, fun σ' hσ' => ?_⟩⟩
    obtain ⟨hσ'R, hl', ht'⟩ := hσ'
    exact hdisj σ' (hsub hσ'R) σ hσ (ht'.symm.trans ht) ⟨z.1, hl', hl⟩
  · intro e τ hτ
    by_cases hS : ∃ σ ∈ orb X R, ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ
    · obtain ⟨σ, hσR, k, hk⟩ := hS
      have hσ := hsub hσR
      have hτ' : MeetsT X c' (face X e σ k) := by
        show MeetsT X c' (fun a => σ (e ▸ k.succAbove a)); rw [hk]; exact hτ
      obtain ⟨σ', hσ', hne, hfk, hneg, huniq⟩ := hface e σ hσ k hτ'
      have hfk' : (fun a => σ' (e ▸ k.succAbove a)) = τ := (show face X e σ' k = face X e σ k from hfk).trans hk
      have hσ'R : σ' ∈ orb X R := hmeet σ' hσ' (meets_of_face X c' e σ' k (by rw [hfk']; exact hτ))
      have hSet : {s | s ∈ orb X R ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => s (e ▸ k.succAbove a)) = τ} =
          {σ, σ'} := by
        ext s; constructor
        · rintro ⟨hs, k'', hk''⟩
          rcases huniq s (hsub hs) k'' (show face X e s k'' = face X e σ k from hk''.trans hk.symm) with
            ⟨h3, -⟩ | ⟨h3, -⟩
          · exact Or.inl h3
          · exact Or.inr h3
        · rintro (h3 | h3)
          · rw [h3]; exact ⟨hσR, k, hk⟩
          · rw [Set.mem_singleton_iff] at h3; rw [h3]; exact ⟨hσ'R, k, hfk'⟩
      have hin : ∀ s ∈ T, (fun a => s (e ▸ k.succAbove a)) = τ →
          (∑ k'' : Fin (Fintype.card X.ι - 1 + 1),
            (if (fun a => s (e ▸ k''.succAbove a)) = τ then ((-1) ^ k''.val : ℤ) else 0)) = (-1) ^ k.val := by
        intro s hs hsk
        rw [Finset.sum_eq_single k]
        · rw [if_pos hsk]
        · intro b _ hb
          rw [if_neg]
          intro hbτ
          rcases huniq s hs b (show face X e s b = face X e σ k from hbτ.trans hk.symm) with ⟨-, h⟩ | ⟨-, h⟩ <;>
            exact hb h
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hSet]
      refine ⟨(Set.finite_singleton σ').insert σ, ?_⟩
      rw [finsum_mem_pair hne.symm, hin σ hσ hk, hin σ' hσ' hfk', hneg]
      ring
    · have hE : {s | s ∈ orb X R ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => s (e ▸ k.succAbove a)) = τ} = ∅ := by
        ext s
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hs, k, hk⟩
        exact hS ⟨s, hs, k, hk⟩
      rw [hE]
      exact ⟨Set.finite_empty, by simp⟩

theorem nhdsTriangulation_of_orderedFan (h : OFanEx) : NeighbourhoodTriangulationExists := nhdsTriangulation_of_fan_of_orbitSelection h orbitSimplexSelection_holds

end ArtinGaloisProofs.FineTriangulationFan

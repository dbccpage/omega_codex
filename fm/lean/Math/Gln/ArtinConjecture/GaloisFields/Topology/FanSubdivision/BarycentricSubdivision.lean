import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.Chains

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.FanBarycentricSubdivision
open Classical ArtinGalois.TFan Set Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E} {P : Set (Finset E)} [FiniteDimensional ℝ E]

theorem fan (hΩ : OpenCone Ω) (hP : IsPolyhedralFan Ω P) :
    IsSimplicialFan Ω {g | ∃ l, l ≠ [] ∧ IsDecreasingChain P l ∧ g = l.map bc} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro g ⟨l, hne, hl, rfl⟩
    refine ⟨by simpa using hne, linearIndependent_barycentres hΩ hP hl, fun v hv => ?_⟩
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hv
    exact mem_openCone_of_mem_positiveCone hΩ hP (hl.1 F hF) (barycentre_mem_PC (hP.sub F (hl.1 F hF)).1)
  · rintro g ⟨l, hne, hl, rfl⟩ h2 k hk
    rw [List.length_map] at h2 hk
    refine ⟨l.eraseIdx k, ?_, ⟨fun F hF => hl.1 F (List.mem_of_mem_eraseIdx hF),
      hl.2.sublist (List.eraseIdx_sublist _ _)⟩, List.eraseIdx_map _ _ _⟩
    intro he
    have := congrArg List.length he
    rw [List.length_eraseIdx_of_lt hk, List.length_nil] at this
    omega
  · intro x hx
    obtain ⟨F, hF, hp⟩ := exists_mem_positiveCone hP hx
    obtain ⟨l, hl, hxl⟩ := chain_exists hΩ hP F hF x hp
    refine ⟨_, ⟨⟨F :: l, by simp, hl, rfl⟩, hxl⟩, ?_⟩
    rintro g ⟨⟨l', -, hl', rfl⟩, hx'⟩
    rw [chain_unique hΩ hP hl' hl hx' hxl]
  · intro x hx
    obtain ⟨N, hN, hfin⟩ := hP.locfin x hx
    refine ⟨N ∩ Ω, Filter.inter_mem hN (hΩ.1.mem_nhds hx), ?_⟩
    set S := {F | F ∈ P ∧ ∃ t : ℝ, 0 < t ∧ (t • (convexHull ℝ (↑F : Set E)) ∩ N).Nonempty}
    let U : Finset (Finset E) := hfin.toFinset.biUnion Finset.powerset
    have hlf : {l : List (Finset E) | l.Nodup ∧ ∀ G ∈ l, G ∈ U}.Finite := by
      refine (Set.finite_range fun m : {m : List {G // G ∈ U} // m.Nodup} => m.1.map Subtype.val).subset ?_
      rintro l ⟨hnd, hU⟩
      refine ⟨⟨l.attach.map fun G => ⟨G.1, hU G.1 G.2⟩, hnd.attach.map fun a b h => ?_⟩, ?_⟩
      · exact Subtype.ext (by simpa using h)
      · simp [List.map_map, Function.comp_def]
    refine (hlf.image fun l => l.map bc).subset ?_
    rintro g ⟨⟨l, hne, hl, rfl⟩, y, hy, hyN, hyΩ⟩
    refine ⟨l, ⟨hl.2.imp fun h => h.ne', ?_⟩, rfl⟩
    rcases l with - | ⟨F, l⟩
    · exact absurd rfl hne
    have h0 : y ≠ 0 := fun h => hΩ.2.2.2.1 (h ▸ hyΩ)
    obtain ⟨t, ht, hc⟩ := exists_smul_mem_convexHull_of_mem_closedCone (mem_closedCone_of_mem_coneOf_chain hP hl hy) h0
    have hFS : F ∈ S := ⟨hl.1 F List.mem_cons_self, t⁻¹, inv_pos.2 ht, y,
      ⟨t • y, hc, inv_smul_smul₀ ht.ne' y⟩, hyN⟩
    intro G hG
    refine Finset.mem_biUnion.2 ⟨F, hfin.mem_toFinset.2 hFS, Finset.mem_powerset.2 ?_⟩
    rcases List.mem_cons.1 hG with rfl | hG
    · exact subset_rfl
    · exact ((List.pairwise_cons.1 hl.2).1 G hG).subset

theorem inv {G : Type} [Group G] (act : G →* (E ≃L[ℝ] E)) (hΩ : OpenCone Ω) (hP : IsPolyhedralFan Ω P) (hI : IsInvariantPolyhedralFan act P) :
    Inv act {g | ∃ l, l ≠ [] ∧ IsDecreasingChain P l ∧ g = l.map bc} := by
  have hbc : ∀ γ (F : Finset E), act γ (bc F) = bc (F.image (act γ)) := fun γ F => by
    simp [bc, Finset.sum_image, Finset.card_image_of_injective _ (act γ).injective]
  have hmap : ∀ γ (l : List (Finset E)),
      (l.map bc).map (act γ) = (l.map fun F => F.image (act γ)).map bc := fun γ l => by
    simp [List.map_map, Function.comp_def, hbc]
  refine ⟨?_, ?_⟩
  · rintro γ g ⟨l, hne, hl, rfl⟩
    refine ⟨_, ⟨l.map fun F => F.image (act γ), by simpa using hne, ⟨?_, ?_⟩, hmap γ l⟩, List.Perm.refl _⟩
    · intro F hF
      obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hF
      exact hI γ K (hl.1 K hK)
    · exact List.pairwise_map.2 (hl.2.imp fun h => (Finset.image_ssubset_image (act γ).injective).2 h)
  · rintro γ g ⟨l, hne, hl, rfl⟩ hperm v hv
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hv
    have hm : act γ (bc F) ∈ l.map bc := hperm.subset (List.mem_map_of_mem (List.mem_map_of_mem hF))
    obtain ⟨K, hK, he⟩ := List.mem_map.1 hm
    have hKe : K = F.image (act γ) :=
      barycentre_injective_on_fan hΩ hP (hl.1 K hK) (hI γ F (hl.1 F hF)) (he.trans (hbc γ F))
    have hc : K.card = F.card := by rw [hKe, Finset.card_image_of_injective _ (act γ).injective]
    let R : Finset E → Finset E → Prop := fun a b => a.card = b.card → a = b
    have h1 : l.Pairwise R := hl.2.imp fun {a b} h he => absurd he (Finset.card_lt_card h).ne'
    have h2 : l.Pairwise (flip R) := h1.imp fun {a b} h he => (h he.symm).symm
    have : K = F := List.Pairwise.forall_of_forall_of_flip (R := R) (fun _ _ _ => rfl) h1 h2 hK hF hc
    rw [← he, this]

end ArtinGaloisProofs.FanBarycentricSubdivision

namespace ArtinGalois.TFan

theorem barySub_holds : ArtinGalois.TFan.BarySub := by
  unfold ArtinGalois.TFan.BarySub
  intro E _ _ _ Ω G _ act P hΩ _ hP hI
  refine ⟨_, ArtinGaloisProofs.FanBarycentricSubdivision.fan hΩ hP, ArtinGaloisProofs.FanBarycentricSubdivision.inv act hΩ hP hI, ?_⟩
  rintro g ⟨l, hne, hl, rfl⟩
  rcases l with - | ⟨F, l⟩
  · exact absurd rfl hne
  exact ⟨F, hl.1 F List.mem_cons_self,
    fun x hx => ArtinGaloisProofs.FanBarycentricSubdivision.exists_smul_mem_convexHull_of_mem_closedCone (ArtinGaloisProofs.FanBarycentricSubdivision.mem_closedCone_of_mem_coneOf_chain hP hl hx.1) hx.2⟩

end ArtinGalois.TFan
end

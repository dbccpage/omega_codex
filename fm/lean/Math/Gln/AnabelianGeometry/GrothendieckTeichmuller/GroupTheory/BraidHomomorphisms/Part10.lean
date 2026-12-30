import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

private theorem fg_equiv_symm_comp_self {I J : Type} (e : J ≃ I) :
    (fg e.symm.toEmbedding).comp (fg e.toEmbedding) = ContinuousMap.id (M I) := by
  ext ⟨a⟩
  show mk (forgetConfiguration e.symm.toEmbedding (forgetConfiguration e.toEmbedding a)) = mk a
  congr 1
  apply Subtype.ext
  funext i
  simp [forgetConfiguration]

private theorem gmap_fg_equiv_left_inv {I J : Type} (e : J ≃ I) (g : G (M I)) :
    profinitePathMap (fg e.symm.toEmbedding) (profinitePathMap (fg e.toEmbedding) g) = g := by
  rw [← profinitePathMap_comp, fg_equiv_symm_comp_self, gmap_id_apply]

private theorem fg_equiv_left_inv {I J : Type} (e : J ≃ I) (a : M I) :
    fg e.symm.toEmbedding (fg e.toEmbedding a) = a := by
  have h := congrArg (fun f : C(M I, M I) => f a) (fg_equiv_symm_comp_self e)
  exact h

private theorem PQ_isNormal (n : ℕ) : (AuxiliaryBraidTypeOfRank n).Normal := by
  exact Subgroup.is_normal_topologicalClosure _

private theorem gmap_inc_ev_mem_loops {b : PuncturedLine a01} (γ δ : Path b b) (w : F2) :
    profinitePathMap (inc a01) (ev (cls γ) (cls δ) w) ∈ ProfiniteFundamentalGroup (inc a01 b) := by
  have h : ev (cls γ) (cls δ) w ∈ ProfiniteFundamentalGroup b :=
    K.ev_mem (ProfiniteFundamentalGroup b) (Subgroup.isClosed_topologicalClosure _) (mem_Pi.2 (cls_mem γ))
      (mem_Pi.2 (cls_mem δ)) w
  exact mem_Pi.2 (P.map _ (mem_Pi.1 h))

private theorem freeEmbedding_mem_pureBraid (w : F2) : e3 w ∈ AuxiliaryBraidTypeOfRank 2 := by
  refine K.ev_mem (AuxiliaryBraidTypeOfRank 2) (Subgroup.isClosed_topologicalClosure _) ?_ ?_ w
  · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨0, rfl⟩)
  · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨1, rfl⟩)

theorem braid_tt_holds : TT := by
  intro ρ m β B e hρ hβ hB hl ht b γ δ hs
  obtain ⟨c1, hc1⟩ := hρ.tri b γ δ hs (finSuccEquiv 2)
  obtain ⟨u, hu, hlu⟩ := hl (Option (Fin 2)) 2 (finSuccEquiv 2) (inc a01 b)
  obtain ⟨u7, hu7, h7⟩ := hβ.cj 2 c1
  obtain ⟨u8, hu8, h8⟩ := ht
  have hfP : ∀ y ∈ ProfiniteFundamentalGroup (inc a01 b),
      ρ 2 (profinitePathMap (fg (finSuccEquiv 2).toEmbedding) y) ∈ AuxiliaryBraidTypeOfRank 2 := fun y hy =>
    (hρ.bij 2 _ _).mapsTo (P.map _ (mem_Pi.1 hy))
  have key : ∀ w, ρ 2 (profinitePathMap (fg (finSuccEquiv 2).toEmbedding)
      (B _ (profinitePathMap (inc a01) (ev (cls γ) (cls δ) w)))) =
      (u * u7 * (c1 * u8 * c1⁻¹)) *
        ρ 2 (profinitePathMap (fg (finSuccEquiv 2).toEmbedding) (profinitePathMap (inc a01) (ev (cls γ) (cls δ) (e w)))) *
        (u * u7 * (c1 * u8 * c1⁻¹))⁻¹ := by
    intro w
    have hm := gmap_inc_ev_mem_loops γ δ w
    have h1 := hlu _ hm ⟨_, hfP _ hm⟩ rfl
    have h2 := h7 ⟨e3 w, freeEmbedding_mem_pureBraid w⟩ ⟨_, hfP _ hm⟩ (hc1 w)
    have h3 := h8 w ⟨e3 w, freeEmbedding_mem_pureBraid w⟩ rfl
    rw [h1, h2, h3, hc1 (e w)]
    group
  have hZ : u * u7 * (c1 * u8 * c1⁻¹) ∈ AuxiliaryBraidTypeOfRank 2 :=
    mul_mem (mul_mem hu hu7) ((PQ_isNormal 2).conj_mem u8 hu8 c1)
  obtain ⟨y, hy, hyZ⟩ := (hρ.bij 2 (fg (finSuccEquiv 2).toEmbedding (inc a01 b))
    (fg (finSuccEquiv 2).toEmbedding (inc a01 b))).surjOn hZ
  have hcm : profinitePathMap (fg (finSuccEquiv 2).symm.toEmbedding) y ∈ P (inc a01 b) (inc a01 b) := by
    have := P.map (fg (finSuccEquiv 2).symm.toEmbedding) hy
    rwa [fg_equiv_left_inv] at this
  have hcy : profinitePathMap (fg (finSuccEquiv 2).toEmbedding) (profinitePathMap (fg (finSuccEquiv 2).symm.toEmbedding) y)
      = y := by
    have := gmap_fg_equiv_left_inv (finSuccEquiv 2).symm y
    simpa using this
  refine ⟨profinitePathMap (fg (finSuccEquiv 2).symm.toEmbedding) y, mem_Pi.2 hcm, fun w => ?_⟩
  have hx := gmap_inc_ev_mem_loops γ δ w
  have hxe := gmap_inc_ev_mem_loops γ δ (e w)
  have hBx : B _ (profinitePathMap (inc a01) (ev (cls γ) (cls δ) w)) ∈ P (inc a01 b) (inc a01 b) :=
    (hB (Option (Fin 2)) _ _).mapsTo (mem_Pi.1 hx)
  have hcx : profinitePathMap (fg (finSuccEquiv 2).symm.toEmbedding) y *
      profinitePathMap (inc a01) (ev (cls γ) (cls δ) (e w)) *
      (profinitePathMap (fg (finSuccEquiv 2).symm.toEmbedding) y)⁻¹ ∈ P (inc a01 b) (inc a01 b) :=
    mem_Pi.1 (mul_mem (mul_mem (mem_Pi.2 hcm) hxe) (inv_mem (mem_Pi.2 hcm)))
  have hf1 := P.map (fg (finSuccEquiv 2).toEmbedding) hBx
  have hf2 := P.map (fg (finSuccEquiv 2).toEmbedding) hcx
  have ef : profinitePathMap (fg (finSuccEquiv 2).toEmbedding) (B _ (profinitePathMap (inc a01) (ev (cls γ) (cls δ) w))) =
      profinitePathMap (fg (finSuccEquiv 2).toEmbedding) (profinitePathMap (fg (finSuccEquiv 2).symm.toEmbedding) y *
      profinitePathMap (inc a01) (ev (cls γ) (cls δ) (e w)) *
      (profinitePathMap (fg (finSuccEquiv 2).symm.toEmbedding) y)⁻¹) :=
    (hρ.bij 2 _ _).injOn hf1 hf2 (by rw [key, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hcy, hyZ])
  have := congrArg (profinitePathMap (fg (finSuccEquiv 2).symm.toEmbedding)) ef
  rwa [gmap_fg_equiv_left_inv, gmap_fg_equiv_left_inv] at this

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

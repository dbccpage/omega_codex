import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Nodes.VertexGroupUniquenessKey

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
open AbsoluteGrothendieck.NodalDataConverse (NSv)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl IsCyclotomicSurfaceExtension)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ}
  {α β : Fin g → (⊤ : Subgroup π.ker)} {G : CuspidalGraphOfGroups π.ker k 0}

theorem mem_flagGroup_of_finite_orbit (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hE : E1 G = ⊤) {v : Fin (G.r + 1)}
    (hNS : NSv p π (G.D v) (G.z v)) {c : π.ker} (hcv : c ∈ G.D v) (hc : MaxCyc c) (hF : HasFiniteConjClassOrbit π c) :
    memConjFlagGroup G c := by
  classical
  obtain ⟨-, hπ, -, hP, -⟩ := hH
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨hD, -, hz⟩ := hG.1.1 v
  have hup : ∀ {a b : G.D v}, a ∈ Cyc b → (a : π.ker) ∈ Cyc (b : π.ker) := fun h =>
    grp_map_mem (G.D v).subtype continuous_subtype_val h
  by_contra hN
  refine hNS ⟨c, hcv⟩ ⟨fun h => hc.1 (congrArg Subtype.val h), fun c' h => ?_⟩ ?_ ?_
  · have h1 := hc.2 c' (grp_le_of_mem (hup (h (grp_self _))))
    exact grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hD (h1 (grp_self _)))
  · rintro ⟨j, t, ht⟩
    obtain ⟨d, -, hd⟩ := hz j
    have h1 := hup ht
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h1
    rw [cyc_conj_eq_cyc_conj _ hd] at h1
    refine hN ⟨(G.ev v j).1, t * d, ?_⟩
    convert h1 using 2
    group
  · obtain ⟨S, hS⟩ := hF
    have hex : ∀ s : π.ker, ∃ w : G.D v, (∃ c' : G.D v, (∃ γ : E, (c' : π.ker) = MulAut.conjNormal γ c) ∧
        ConjCyc s c') → (∃ γ : E, (w : π.ker) = MulAut.conjNormal γ c) ∧ ConjCyc s w := fun s => by
      by_cases h : ∃ c' : G.D v, (∃ γ : E, (c' : π.ker) = MulAut.conjNormal γ c) ∧ ConjCyc s c'
      · obtain ⟨c', h⟩ := h
        exact ⟨c', fun _ => h⟩
      · exact ⟨1, fun h' => absurd h' h⟩
    choose w hw using hex
    refine ⟨S.image w, fun γ _ c' hc' => ?_⟩
    obtain ⟨s, hs, hsc⟩ := hS γ c' hc'
    obtain ⟨-, hsw⟩ := hw s ⟨c', ⟨γ, Subtype.ext hc'⟩, hsc⟩
    refine ⟨w s, Finset.mem_image_of_mem _ hs, ?_⟩
    obtain ⟨f, hf⟩ := conjCyc_trans (conjCyc_symm₂ hsw) hsc
    have hN' : ¬ memConjFlagGroup G (c' : π.ker) := fun h => by
      have h1 := fg_conj hπ hE γ⁻¹ h
      rw [show (c' : π.ker) = MulAut.conjNormal γ c from Subtype.ext hc', map_inv,
        MulAut.inv_apply_self] at h1
      exact hN h1
    have h2 : f⁻¹ * c' * f ∈ Cyc (w s : π.ker) := (mem_cyc_conj_iff₂ _ _ _).1 (hf ▸ grp_self _)
    have h3 : Cyc (w s : π.ker) ≤ G.D v :=
      Subgroup.topologicalClosure_minimal _ (by rw [Subgroup.zpowers_le]; exact (w s).2) hD
    have hfD := nd0_key hP hG c'.2 (h3 h2) hN'
    refine ⟨⟨f, hfD⟩, le_antisymm (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hD ?_))
      (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hD ?_))⟩
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact hf.le (grp_self _)
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact hf.ge (grp_self _)
end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal

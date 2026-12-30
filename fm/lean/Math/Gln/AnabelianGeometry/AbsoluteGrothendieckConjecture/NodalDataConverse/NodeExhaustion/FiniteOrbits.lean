import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodeExhaustion.UniqueVertexGroupKey

namespace AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}

omit [TotallyDisconnectedSpace E] in
theorem conjCyclic_flag_conjNormal (hπ : Continuous π) (hE : E1 G = ⊤) (γ : E) (b : GraphFlag k n) :
    ConjCyc (G.y b) (MulAut.conjNormal γ (G.y b)) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have h0 : γ ∈ E1 G := hE ▸ Subgroup.mem_top γ
  have h1 := Subgroup.mem_iInf.1 h0 b
  rw [sup_comm, Subgroup.mem_sup_of_normal_left] at h1
  obtain ⟨f, hf, m, hm, rfl⟩ := h1
  refine ⟨⟨f, hf⟩, ?_⟩
  rw [← cyc_conj_eq_cyc_conj ⟨f, hf⟩ ((as_NE_cyc _ _).1 hm.2)]
  congr 1
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  group

omit [TotallyDisconnectedSpace E] in
theorem fg_conj (hπ : Continuous π) (hE : E1 G = ⊤) (γ : E) {z : π.ker} (h : memConjFlagGroup G z) :
    memConjFlagGroup G (MulAut.conjNormal γ z) := by
  obtain ⟨b, t, ht⟩ := h
  obtain ⟨s, hs⟩ := conjCyclic_flag_conjNormal hπ hE γ b
  have h1 := grp_map_mem ((MulAut.conjNormal γ : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π γ) ht
  simp only [MonoidHom.coe_coe, map_mul, map_inv] at h1
  rw [cyc_conj_eq_cyc_conj _ hs] at h1
  refine ⟨b, MulAut.conjNormal γ t * s, ?_⟩
  convert h1 using 2
  group

omit [TotallyDisconnectedSpace E] in
theorem finiteOrbit_of_conjCyclic_edge (hπ : Continuous π) (hE : E1 G = ⊤) {z : π.ker} {e : Fin k} (h : ConjCyc (G.c e) z) :
    HasFiniteConjClassOrbit π z := by
  refine ⟨{G.c e}, fun γ c' hc' => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  have e1 : c' = MulAut.conjNormal γ z := Subtype.ext hc'
  rw [e1]
  exact conjCyc_trans (conjCyclic_flag_conjNormal hπ hE γ _)
    (conjCyc_map ((MulAut.conjNormal γ : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π γ) h)

theorem memConjFlagGroup_of_finiteOrbit (hPT : PT_Cut p) (hH : Hyp p π α β x) (hG : G.Good p x g) (hE : E1 G = ⊤) {v : Fin (G.r + 1)}
    (hNS : NSv p π (G.D v) (G.z v)) {c : π.ker} (hcv : c ∈ G.D v) (hc : MaxCyc c) (hF : HasFiniteConjClassOrbit π c) :
    memConjFlagGroup G c := by
  classical
  obtain ⟨-, hπ, -, hP, hM, -, -⟩ := hH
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
    have hfD := key_mem_vertexGroup_of_conj_mem hPT hP hM hG c'.2 (h3 h2) hN'
    refine ⟨⟨f, hfD⟩, le_antisymm (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hD ?_))
      (grp_le_of_mem (ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ hD ?_))⟩
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact hf.le (grp_self _)
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact hf.ge (grp_self _)
end
end AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion

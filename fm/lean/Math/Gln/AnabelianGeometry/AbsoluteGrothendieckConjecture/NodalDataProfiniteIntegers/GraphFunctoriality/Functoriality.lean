import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.LevelTreesNaturality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.LevelStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.Stabilisers

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.LevelTreeComparison AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Lv
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups as_symm_cont as_cont)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsOpenNormalInExtension)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups Nod Can)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F'] [TopologicalSpace F']
  [IsTopologicalGroup F']
theorem conj_inf_sup_residual {N : Subgroup F} (hN : N.Normal) (f : F) (X : Subgroup F) :
    cj f ((X ⊓ N) ⊔ Op p N) = (cj f X ⊓ N) ⊔ Op p N := by
  have h : f ∈ nz N := by rw [nz, Subgroup.normalizer_eq_top]; trivial
  rw [cj_sup_distrib, cj_inf_distrib, cj_Op_of_mem_nz h, mem_normaliser_iff_conj_eq.1 h]

theorem st_gen {N X : Subgroup F} {N2 Y : Subgroup F'} (hN : N.Normal) (hN2 : N2.Normal) {φ : F ≃* F'} {f : F'}
    (h : ((cj 1 X ⊓ N) ⊔ Op p N).map φ.toMonoidHom = (cj f Y ⊓ N2) ⊔ Op p N2) {d : F} (hd : d ∈ X) :
    cj (f⁻¹ * φ d * f) Y ⊓ N2 ≤ (Y ⊓ N2) ⊔ Op p N2 := by
  have h1 := map_cj_mulEquiv φ d ((cj 1 X ⊓ N) ⊔ Op p N)
  rw [conj_inf_sup_residual hN, cj_one_left, cj_eq_self_of_mem hd] at h1
  rw [cj_one_left] at h
  rw [h, ← conj_inf_sup_residual hN2] at h1
  have h2 := congrArg (cj f⁻¹) h1
  rw [cj_inv_cj₂, ← cj_mul_left, ← cj_mul_left, conj_inf_sup_residual hN2] at h2
  exact h2 ▸ le_sup_left

theorem exists_edge_conjProcyclic_map {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {x : Fin n → F} (hS : HasHyperbolicVertexGroups G x) (hR : IsRigidProfiniteGraph G)
    {φ : F ≃* F'} (hφ : Continuous φ)
    (h : ∀ e : Fin k, ∃ (e' : Fin k') (f : F'), ∀ d ∈ Cyc (G.c e), f⁻¹ * φ d * f ∈ Cyc (G'.c e'))
    (h' : ∀ e : Fin k', ∃ (e' : Fin k) (f : F), ∀ d ∈ Cyc (G'.c e), f⁻¹ * φ.symm d * f ∈ Cyc (G.c e'))
    (e : Fin k) : ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e)) := by
  obtain ⟨e', f, h1⟩ := h e
  obtain ⟨e'', f', h2⟩ := h' e'
  have h3 := h1 _ (grp_self _)
  obtain ⟨rfl, h4⟩ := edge_eq_and_mem_of_conj_mem_procyclic hS hR e e'' (f := φ.symm f * f') (by simpa [mul_assoc] using h2 _ h3)
  refine ⟨e', f, le_antisymm (grp_le_of_mem ?_) (grp_le_of_mem ?_)⟩
  · simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ f h3
  · simpa [mul_assoc] using grp_map_mem (φ : F →* F') hφ
      (mul_mem (mul_mem h4 (h2 _ (grp_self _))) (inv_mem h4))
end

variable {Γ Γ' : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [Group E'] [TopologicalSpace E']
  [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π : E →* Γ} {π' : E' →* Γ'}

theorem exists_level_subgroup_le (M : OpenNormalSubgroup π.ker) : ∃ N : Subgroup π.ker, IsOpenNormalInExtension p π N ∧ N ≤ M.toSubgroup := by
  obtain ⟨U, hU, e⟩ := isOpen_induced_iff.1 M.isOpen'
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (show (1 : π.ker) ∈ Subtype.val ⁻¹' U from e ▸ M.one_mem)
  exact ⟨V.toSubgroup.comap π.ker.subtype, ⟨V.isOpen'.preimage continuous_subtype_val, fun γ u hu =>
    V.isNormal'.conj_mem _ hu γ⟩, fun u hu => (show u ∈ M.carrier from e ▸ hV hu)⟩

theorem normal_of_nml {N : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) : N.Normal := ⟨fun u hu f => h.2 (f : E) u hu⟩

theorem st_fhalf (h1 : Con_Cut) (h2 : Cov_Cut) (h3 : Cpl_Cut p) (hp : p ≠ 2) {g g' n k k' : ℕ} {α β : Fin g → π.ker}
    {x : Fin n → π.ker} {α' β' : Fin g' → π'.ker} {x' : Fin n → π'.ker} {G : CuspidalGraphOfGroups π.ker k n} {G' : CuspidalGraphOfGroups π'.ker k' n}
    {Θ : E ≃* E'} {φ : π.ker ≃* π'.ker} {u : ProfiniteInt₂ˣ} (H : ProfiniteNodalTheorem.MarkedSurfaceExtensionHypotheses p π α β x) (H' : ProfiniteNodalTheorem.MarkedSurfaceExtensionHypotheses p π' α' β' x')
    (hC : Can p π x G) (hN' : Nod p π' x' g' G') (hC' : Can p π' x' G') (hnv : ∀ v : Fin (G'.r + 1), 1 ≤ G'.nv v)
    (hφ : Continuous φ) (hΘ : ∀ y : π.ker, (φ y : E') = Θ y) (hM : MkA x x' φ u) :
    (∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : π'.ker), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w) ∧
    ∀ e : Fin k, ∃ (e' : Fin k') (f : π'.ker), ∀ d ∈ Cyc (G.c e), f⁻¹ * φ d * f ∈ Cyc (G'.c e') := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π H.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' H'.2.1
  have key : ∀ N2 : Subgroup π'.ker, IsOpenNormalInExtension p π' N2 → ∃ N : Subgroup π.ker, IsOpenNormalInExtension p π N ∧ N2 = N.map φ.toMonoidHom :=
    fun N2 h => ⟨N2.comap φ.toMonoidHom, ⟨h.1.preimage hφ, fun γ a ha => by
      change φ _ ∈ N2
      rw [map_conjNormal_of_restrict hΘ]
      exact h.2 _ _ ha⟩, (Subgroup.map_comap_eq_self_of_surjective φ.surjective N2).symm⟩
  refine ⟨fun v => ?_, fun e => ?_⟩
  · obtain ⟨w, f, h⟩ := st_cpt G'.D (fun w => (hN'.1.1 w).1) (φ '' G.D v) fun M => by
      obtain ⟨N2, a1, a2⟩ := exists_level_subgroup_le M
      obtain ⟨N, a3, a4⟩ := key N2 a1
      obtain ⟨w, f, h⟩ := ((hC' N2 a1).1 _).1
        ((st_move hp H H' hΘ hφ hM a1.1 a4 _).1 (((hC N a3).1 _).2 ⟨v, 1, rfl⟩))
      refine ⟨w, f, ?_⟩
      rintro _ ⟨d, hd, rfl⟩
      exact st_sup a2 ((st_nz h1 h2 h3 hp H'.2.2.2.1 hN'.1 hN'.2.2.2.1 hnv a1.1 (normal_of_nml a1) _).1 w
        (st_gen (normal_of_nml a3) (normal_of_nml a1) h hd))
    exact ⟨w, f, fun d hd => h _ ⟨d, hd, rfl⟩⟩
  · obtain ⟨w, f, h⟩ := st_cpt (fun i => Cyc (G'.c i)) (fun _ => Subgroup.isClosed_topologicalClosure _)
      (φ '' Cyc (G.c e)) fun M => by
      obtain ⟨N2, a1, a2⟩ := exists_level_subgroup_le M
      obtain ⟨N, a3, a4⟩ := key N2 a1
      obtain ⟨w, f, h⟩ := ((hC' N2 a1).2 _).1
        ((st_move hp H H' hΘ hφ hM a1.1 a4 _).2 (((hC N a3).2 _).2 ⟨e, 1, rfl⟩))
      refine ⟨w, f, ?_⟩
      rintro _ ⟨d, hd, rfl⟩
      exact st_sup a2 ((st_nz h1 h2 h3 hp H'.2.2.2.1 hN'.1 hN'.2.2.2.1 hnv a1.1 (normal_of_nml a1) _).2 w
        (st_gen (normal_of_nml a3) (normal_of_nml a1) h hd))
    exact ⟨w, f, fun d hd => h _ ⟨d, hd, rfl⟩⟩

variable (p) in
theorem st_fun (hRig : st_Rig p) (h1 : Con_Cut) (h2 : Cov_Cut) (h3 : Cpl_Cut p) : FunAuxiliaryStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x Γ' E' _ _ _ _ _ _ π' g' α' β' x' k k' G G' Θ φ u H H' hN hC hN' hC' hΘ h hM
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π H.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' H'.2.1
  have hφ := as_cont Θ φ hΘ h
  have hs := as_symm_cont φ hφ
  obtain ⟨hR, hc, hnv⟩ := hRig hp _ k n G x H.2.2.2.1 hN.1 hN.2.2.2.1
  obtain ⟨hR', -, hnv'⟩ := hRig hp _ k' n G' x' H.2.2.2.1 hN'.1 hN'.2.2.2.1
  obtain ⟨a1, a2⟩ := st_fhalf h1 h2 h3 hp H H' hC hN' hC' hnv' hφ h hM
  obtain ⟨b1, b2⟩ := st_fhalf h1 h2 h3 hp H' H hC' hN hC hnv hs (st_th_symm h) (st_mk_symm hφ hM)
  refine st_core H.2.2.2.1 hN.1 hN'.1 hR hR' hc hnv hφ hM (exists_edge_conjProcyclic_map hN.1 hR hφ a2 b2) (fun e' => ?_) a1 b1
  obtain ⟨e, he⟩ := exists_edge_conjProcyclic_map (φ := φ.symm) hN'.1 hR' hs b2 a2 e'
  exact ⟨e, conjCyc_symm₂ (by simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : π.ker →* π'.ker) hφ he)⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups

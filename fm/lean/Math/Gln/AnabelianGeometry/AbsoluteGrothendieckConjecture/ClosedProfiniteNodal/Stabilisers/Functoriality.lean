import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.Functoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Stabilisers.LevelTrees
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Stabilisers.LevelStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Stabilisers.Main

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.LevelTreeComparison AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Lv
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups as_symm_cont as_cont)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsOpenNormalInExtension)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {Γ Γ' : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [Group E'] [TopologicalSpace E']
  [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π : E →* Γ} {π' : E' →* Γ'}

theorem st_fhalf (h1 : Con_Cut) (h2 : Cov_Cut) (h3 : Cpl_Cut p) (hp : p ≠ 2) {g g' n k k' : ℕ} {α β : Fin g → π.ker}
    {x : Fin n → π.ker} {α' β' : Fin g' → π'.ker} {x' : Fin n → π'.ker} {G : CuspidalGraphOfGroups π.ker k n} {G' : CuspidalGraphOfGroups π'.ker k' n}
    {Θ : E ≃* E'} {φ : π.ker ≃* π'.ker} (H : IsClosedSurfaceGroupExtension p π α β x) (H' : IsClosedSurfaceGroupExtension p π' α' β' x')
    (hC : Can p π x G) (hN' : Nod p π' x' g' G') (hC' : Can p π' x' G') (hnv : ∀ v : Fin (G'.r + 1), 1 ≤ G'.nv v)
    (hφ : Continuous φ) (hΘ : ∀ y : π.ker, (φ y : E') = Θ y) :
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
        ((st_move hp hΘ hφ ⟨_, ((hC' N2 a1).1 _).2 ⟨0, 1, rfl⟩⟩ a4 _).1 (((hC N a3).1 _).2 ⟨v, 1, rfl⟩))
      refine ⟨w, f, ?_⟩
      rintro _ ⟨d, hd, rfl⟩
      exact st_sup a2 ((st_nz h1 h2 h3 hp H'.2.2.2.1 hN'.2.2.1.2 hN'.1 hN'.2.2.2.1 hnv a1.1 (normal_of_nml a1) _).1 w
        (st_gen (normal_of_nml a3) (normal_of_nml a1) h hd))
    exact ⟨w, f, fun d hd => h _ ⟨d, hd, rfl⟩⟩
  · obtain ⟨w, f, h⟩ := st_cpt (fun i => Cyc (G'.c i)) (fun _ => Subgroup.isClosed_topologicalClosure _)
      (φ '' Cyc (G.c e)) fun M => by
      obtain ⟨N2, a1, a2⟩ := exists_level_subgroup_le M
      obtain ⟨N, a3, a4⟩ := key N2 a1
      obtain ⟨w, f, h⟩ := ((hC' N2 a1).2 _).1
        ((st_move hp hΘ hφ ⟨_, ((hC' N2 a1).1 _).2 ⟨0, 1, rfl⟩⟩ a4 _).2 (((hC N a3).2 _).2 ⟨e, 1, rfl⟩))
      refine ⟨w, f, ?_⟩
      rintro _ ⟨d, hd, rfl⟩
      exact st_sup a2 ((st_nz h1 h2 h3 hp H'.2.2.2.1 hN'.2.2.1.2 hN'.1 hN'.2.2.2.1 hnv a1.1 (normal_of_nml a1) _).2 w
        (st_gen (normal_of_nml a3) (normal_of_nml a1) h hd))
    exact ⟨w, f, fun d hd => h _ ⟨d, hd, rfl⟩⟩

variable (p) in
theorem st_fun (hRig : st_Rig p) (h1 : Con_Cut) (h2 : Cov_Cut) (h3 : Cpl_Cut p) : FunAuxiliaryStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x Γ' E' _ _ _ _ _ _ π' g' α' β' x' k k' G G' Θ φ H H' hN hC hN' hC' hΘ h
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π H.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' H'.2.1
  have hφ := as_cont Θ φ hΘ h
  have hs := as_symm_cont φ hφ
  obtain ⟨hR, hc, hnv⟩ := hRig hp _ k n G x H.2.2.2.1 hN.2.2.1.2 hN.1 hN.2.2.2.1
  obtain ⟨hR', -, hnv'⟩ := hRig hp _ k' n G' x' H.2.2.2.1 hN'.2.2.1.2 hN'.1 hN'.2.2.2.1
  obtain ⟨a1, a2⟩ := st_fhalf h1 h2 h3 hp H H' hC hN' hC' hnv' hφ h
  obtain ⟨b1, b2⟩ := st_fhalf h1 h2 h3 hp H' H hC' hN hC hnv hs (st_th_symm h)
  refine st_core H.2.2.2.1 hN.2.2.1.2 hN.1 hN'.1 hR hR' hc hnv hφ (exists_edge_conjProcyclic_map hN.1 hR hφ a2 b2) (fun e' => ?_) a1 b1
  obtain ⟨e, he⟩ := exists_edge_conjProcyclic_map (φ := φ.symm) hN'.1 hR' hs b2 a2 e'
  exact ⟨e, conjCyc_symm₂ (by simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : π.ker →* π'.ker) hφ he)⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem

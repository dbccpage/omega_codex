import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.ProPExtensionOfCovering
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.CoveringVertexEdgeImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Main

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
open AbsoluteGrothendieck.ProfiniteNodalTheorem (Nod WeightConditionAtOpenSubgroup)
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem isClosed_conj_and_image_covers {A X : Subgroup E} (h1 : IsClosed (X : Set E)) (h2 : X.map π = A.map π) (f : π.ker) :
    IsClosed (cj (f : E) X : Set E) ∧ ∀ a ∈ A, ∃ s ∈ cj (f : E) X, π s = π a := by
  refine ⟨(h1.isCompact.image (IsTopologicalGroup.continuous_conj (f : E))).isClosed, fun a ha => ?_⟩
  obtain ⟨s, s1, s2⟩ := h2.ge ⟨a, ha, rfl⟩
  exact ⟨_, mul_mul_inv_mem_conjSubgroup _ s1, by rw [map_mul, map_mul, map_inv, show π f = 1 from f.2, s2]; group⟩

theorem exists_level_vertices_edges_iff (hCon : Con_Cut) (hCov : Cov_Cut) (hCpl : Cpl_Cut p) (hSt : Stab_Cut p) (hp : p ≠ 2) {g n k : ℕ}
    {α β : Fin g → π.ker} {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} (H : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G)
    {N : Subgroup π.ker} (hN : IsOpenNormalInExtension p π N) : WeightConditionAtOpenSubgroup p π N ∧ ∃ L : LevelTreeComparison.Lv x N, L.IsProPLevelWithTree π ∧
      (∀ W : Subgroup π.ker, W ∈ L.vt ↔ ∃ (v : Fin (G.r + 1)) (f : π.ker), W = (cj f (G.D v) ⊓ N) ⊔ Op p N) ∧
      ∀ C : Subgroup π.ker, C ∈ L.ed ↔ ∃ (e : Fin k) (f : π.ker), C = (cj f (Cyc (G.c e)) ⊓ N) ⊔ Op p N := by
  obtain ⟨-, s2, -, s4, -, -, s7, s8, -⟩ := hSt hp Γ E π g n α β x k G H hG
  have ⟨hΓ, hπ, hs, hn, _⟩ := H
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  obtain ⟨k', n', S, A, pv, fv, pb, fb, hC, c1, c2⟩ := hCov π.ker k n G x N hG.1 hG.2.2.2.1 s2 hN.1
    ⟨fun u hu f => hN.2 f u hu⟩
  have hn' : 1 ≤ n' := by
    obtain ⟨b, ⟨h1, -⟩, -⟩ := hC.2.2.2.1 (Sum.inr ⟨0, hn⟩) 1
    obtain ⟨j, -⟩ := covering_leg_of_image_leg hC h1
    exact j.pos
  obtain ⟨EU, Γ1, E2, _, _, _, _, _, _, π1, Q, q, hle, hQ, hE⟩ := exists_level_quotient_subset_mul hΓ hπ hs hN s4
    (Sum.elim (fun w => cj (fv w : E) (VertexStabiliser₂ G (pv w))) fun b => cj (fb b : E) (St G (pb b)))
    (Sum.rec (fun w => isClosed_conj_and_image_covers (s7 _).1 (s7 _).2.1 _) fun b => isClosed_conj_and_image_covers (s8 _).1 (s8 _).2.2.1 _)
  have hq := hQ.2.2.2.2.2.2.2.2.2
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hQ.2.2.2.1
  obtain ⟨g1, α1, β1, x1, A1, d, hP, hM, hA, hR, d1, d2, d3⟩ := hCpl hCon hp π.ker N π1.ker q k' n' S A _ hN.1 hq hn' c1 c2
  choose s hs1 using fun j => isConj_iff.1 (hA.2.2.2.2.2.2 j)
  choose s0 hs0 using fun j => hq.2.1 (s j)
  obtain ⟨cb, tb, hL, h1⟩ := exists_lst_cusp_elements_conj hC hG.1.2.2 fun j => s0 j * d (Sum.inr j)
  have hI : Img x q cb tb x1 := fun j u hu => by
    rw [show u = s0 j * (d (Sum.inr j) * A.y (Sum.inr j) * (d (Sum.inr j))⁻¹) * (s0 j)⁻¹ from Subtype.ext (by
      rw [hu, h1]; simp [mul_assoc]), map_mul, map_mul, map_inv, ← (d2 _).2, hs0]
    exact hs1 j
  obtain ⟨hW, hNd⟩ := exists_proP_extension_of_covering hSt hp H hG hN hC hQ (fun w => hE (Sum.inl w)) (fun b => hE (Sum.inr b)) hP hM hA d1 d2 d3
    hL hI
  exact ⟨⟨EU, Γ1, E2, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, hQ, hW⟩,
    { F1 := π1.ker, q := q, g1 := g1, n1 := n', α1 := α1, β1 := β1, y := x1, cb := cb, tb := tb, k := k', G := A1.gr },
    ⟨hN.1, hq, hP, hL, hI, hM, hA, hR, fun z z1 z2 =>
      (finiteOrbit_iff_of_proP_quotient p ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds hπ hN.1 hle hQ z).trans (hNd z z1 z2)⟩,
    covering_vertex_edge_images_iff hN.1 hC hq (fun w => (d1 w).1) fun b => (d2 b).2⟩

variable (p) in
theorem graphGivesLevelTrees_of_covering (hCon : Con_Cut) (hCov : Cov_Cut) (hCpl : Cpl_Cut p) (hSt : Stab_Cut p) : SpecialCaseStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x k G H hG
  have ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
  have hW : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := ProfiniteNodalTheorem.levelChainCofinal_holds₅ p Γ E π a2 fun N hN => by
    obtain ⟨Ω, hΩ, eΩ⟩ := isOpen_induced_iff.1 hN
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hΩ (by
      change (1 : π.ker) ∈ Subtype.val ⁻¹' Ω
      rw [eΩ]; exact N.one_mem)
    have hU : IsOpenNormalInExtension p π (W.toSubgroup.subgroupOf π.ker) :=
      ⟨W.isOpen.preimage continuous_subtype_val, fun e u hu => W.isNormal'.conj_mem _ hu e⟩
    refine ⟨_, fun f hf => ?_, hU, (exists_level_vertices_edges_iff hCon hCov hCpl hSt hp H hG hU).1⟩
    change f ∈ (N : Set π.ker)
    rw [← eΩ]; exact hW hf
  refine ⟨hW, fun N hN => ?_⟩
  obtain ⟨L, l1, l2⟩ := (exists_level_vertices_edges_iff hCon hCov hCpl hSt hp H hG hN).2
  obtain ⟨-, h1, h2, -⟩ := (LevelTreeComparison.levelTrees_holds p hp Γ E π g n α β x ⟨a1, a2, a3, a4, a5, a6, a7, hW⟩ N hN.1).2.2.1 L l1
  rwa [← h1, ← h2]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups

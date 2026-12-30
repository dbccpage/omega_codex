import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.MarkedExtension.ProPCovering
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.ConverseStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Statement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
open AbsoluteGrothendieck.ProfiniteNodalTheorem (WeightConditionAtOpenSubgroup)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl IsCyclotomicSurfaceExtension)
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem exists_level_vertices_iff_conj_inf_sup (hCon : Con_Cut) (hCov : Cov_Cut) (hCpl : Cpl_Cut p) (hSt : Stab_Cut p) (hHT : ClosedProPSurfaceNodal.HT_Cut p)
    (hLk : NodalSurfaceGroup.Link_Cut p) (hNd : ClosedProPSurfaceNodal.Nod_Cut p) (hp : p ≠ 2) {g k : ℕ}
    {α β : Fin g → π.ker} {G : CuspidalGraphOfGroups π.ker k 0} (H : IsClosedSurfaceGroupExtension p π α β (nl π.ker)) (hG : Nod p π (nl π.ker) g G)
    {N : Subgroup π.ker} (hN : IsOpenNormalInExtension p π N) :
    (∃ (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1)
      (_ : IsTopologicalGroup E1) (_ : CompactSpace E1) (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1)
      (π1 : E1 →* Γ1) (Q : EU →* E1) (q : N →* π1.ker) (g1 : ℕ) (α1 β1 : Fin g1 → π1.ker), Quo p π N EU π1 Q q ∧
      IsCyclotomicSurfaceExtension p π1 (ProfiniteSurfaceLocalTheorem.tp α1) (ProfiniteSurfaceLocalTheorem.tp β1) ∧ NodalSurfaceGroup.HasNode π1) ∧ ClosedGroupLevels.HasFiniteProcyclicOrbit π N ∧
    ∃ L : LevelTreeComparison.Lv (nl π.ker) N, ClosedGroupLevels.LIs π L ∧
      (∀ W : Subgroup π.ker, W ∈ L.vt ↔ ∃ (v : Fin (G.r + 1)) (f : π.ker), W = (cj f (G.D v) ⊓ N) ⊔ Op p N) ∧
      ∀ C : Subgroup π.ker, C ∈ L.ed ↔ ∃ (e : Fin k) (f : π.ker), C = (cj f (Cyc (G.c e)) ⊓ N) ⊔ Op p N := by
  obtain ⟨-, s2, -, s4, -, -, s7, s8, -⟩ := hSt hp Γ E π g 0 α β _ k G H hG
  have ⟨hΓ, hπ, hs, _⟩ := H
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  obtain ⟨k', n', S, A, pv, fv, pb, fb, hC, c1, c2⟩ := hCov π.ker k 0 G _ N hG.1 hG.2.2.2.1 s2 hN.1
    ⟨fun u hu f => hN.2 f u hu⟩
  obtain rfl : n' = 0 := Nat.eq_zero_of_not_pos fun h => (hC.2.2.2.2.2 ⟨0, h⟩).elim fun j _ => j.elim0
  obtain ⟨b0, ⟨h0, -⟩, -⟩ := hC.2.2.2.1 (Sum.inl (⟨0, hG.2.2.1.2⟩, true)) 1
  obtain ⟨e0, -⟩ := exists_edge_flag_of_image_edge_flag hC h0
  obtain ⟨EU, Γ1, E2, _, _, _, _, _, _, π1, Q, q, hle, hQ, hE⟩ := exists_level_quotient_subset_mul hΓ hπ hs hN s4
    (Sum.elim (fun w => cj (fv w : E) (VertexStabiliser₂ G (pv w))) fun b => cj (fb b : E) (St G (pb b)))
    (Sum.rec (fun w => isClosed_conj_and_image_covers (s7 _).1 (s7 _).2.1 _) fun b => isClosed_conj_and_image_covers (s8 _).1 (s8 _).2.2.1 _)
  have hq := hQ.2.2.2.2.2.2.2.2.2
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hQ.2.2.2.1
  obtain ⟨g1, α1, β1, x1, A1, d, hP, hM, hA, hR, d1, d2, d3⟩ := hCpl hCon hp π.ker N π1.ker q k' 0 S A _ hN.1 hq rfl e0.pos c1 c2
  obtain rfl : x1 = nl π1.ker := funext fun j => j.elim0
  obtain ⟨hW, hNo⟩ := exists_proP_extension_of_covering₂ hSt hHT hLk hNd hp H hG hN hC hQ (fun w => hE (Sum.inl w)) (fun b => hE (Sum.inr b)) hP
    hM.2 hA d1 d2 d3
  have m1 := hA.2.1.1 e0
  have m2 := (hNo _ m1.1 m1.2).2 ⟨e0, 1, by rw [one_mul, inv_one, mul_one]⟩
  exact ⟨⟨EU, Γ1, E2, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, g1, α1, β1, hQ, hW,
      _, m1.1, m2⟩,
    ⟨π1.ker, _, _, inferInstance, inferInstance, inferInstance, inferInstance, q, _, hq, m1.1,
      (finiteOrbit_iff_of_proP_quotient p ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds hπ hN.1 hle hQ _).2 m2⟩,
    { F1 := π1.ker, q := q, g1 := g1, n1 := 0, α1 := α1, β1 := β1, y := nl _, cb := id, tb := nl _, k := k', G := A1.gr },
    ⟨hN.1, hq, hP, fun c => c.elim0, fun c => c.elim0, hM, hA, hR, fun z z1 z2 =>
      (finiteOrbit_iff_of_proP_quotient p ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds hπ hN.1 hle hQ z).trans (hNo z z1 z2)⟩,
    covering_vertex_edge_images_iff hN.1 hC hq (fun w => (d1 w).1) fun b => (d2 b).2⟩

theorem exists_le_nml_of_isOpen {N : Subgroup π.ker} (hN : IsOpen (N : Set π.ker)) : ∃ U ≤ N, IsOpenNormalInExtension p π U := by
  obtain ⟨Ω, hΩ, eΩ⟩ := isOpen_induced_iff.1 hN
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hΩ (by
    change (1 : π.ker) ∈ Subtype.val ⁻¹' Ω
    rw [eΩ]; exact N.one_mem)
  refine ⟨W.toSubgroup.subgroupOf π.ker, fun f hf => ?_,
    W.isOpen.preimage continuous_subtype_val, fun e u hu => W.isNormal'.conj_mem _ hu e⟩
  change f ∈ (N : Set π.ker)
  rw [← eΩ]; exact hW hf

variable (p) in
theorem closedNodalConverse_of_levelTrees (hCon : Con_Cut) (hCov : Cov_Cut) (hCpl : Cpl_Cut p) (hSt : Stab_Cut p) (hHT : ClosedProPSurfaceNodal.HT_Cut p)
    (hLk : NodalSurfaceGroup.Link_Cut p) (hNd : ClosedProPSurfaceNodal.Nod_Cut p) (hCi : ClosedProPSurfaceNodal.NodeGivesCircleWithSection p) (hNu : ClosedGroupLevels.QuotientGenusAndHomologyAction p)
    (hLv : ClosedGroupLevels.LevelTrees p) : ClosedNodalConverse p := by
  intro hp Γ E _ _ _ _ _ _ π g α β k G ⟨a1, a2, a3, a4, a5⟩ ⟨hk, b1, b2, b3, b4⟩
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p a2
  have H : IsClosedSurfaceGroupExtension p π α β (nl π.ker) := ⟨a1, a2, a3, rfl, by omega, a5⟩
  have lv := fun (N : Subgroup π.ker) (hN : IsOpenNormalInExtension p π N) =>
    exists_level_vertices_iff_conj_inf_sup hCon hCov hCpl hSt hHT hLk hNd hp H ⟨b1, b2, ⟨b3, hk⟩, b4⟩ hN
  have hW : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := ProfiniteNodalTheorem.levelChainCofinal_holds₅ p Γ E π a2 fun N hN => by
    obtain ⟨U, u1, u2⟩ := exists_le_nml_of_isOpen hN
    obtain ⟨EU, Γ1, E2, _, _, _, _, _, _, π1, Q, q, g1, α1, β1, hQ, c, -⟩ := (lv U u2).1
    exact ⟨U, u1, u2, EU, Γ1, E2, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, hQ,
      c.2.2.2.2.2.2⟩
  have h2 : ClosedGroupLevels.H2O p π α β := by
    obtain ⟨EU, Γ1, E2, _, _, _, _, _, _, π1, Q, q, g1, α1, β1, hQ, c, -⟩ := (lv ⊤ ⟨isOpen_univ, fun _ _ _ => trivial⟩).1
    have ⟨_, q2, q3, q4, q5, _, q7, q8, _, q10⟩ := hQ
    have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p q4
    refine ⟨Γ1, q3, fun e he => ?_⟩
    obtain ⟨γ, hγ⟩ := q5 ⟨_, he⟩
    obtain ⟨e1, rfl⟩ := q7 γ
    have h3 : π e1 = π e := Subtype.ext ((q8 e1).symm.trans (congrArg Subtype.val hγ))
    have h4 : e ∈ EU := by
      have := EU.mul_mem ((q2 ⟨e * (e1 : E)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, h3, mul_inv_cancel]⟩).2
        trivial) e1.2
      rwa [inv_mul_cancel_right] at this
    have h5 := c.2.2.2.2.2.1 (Q ⟨e, h4⟩)
    rw [MarkedGraphOfGroups.chE, q8] at h5
    exact (((hNu _ g 0 α β _ ⊤ _ q rfl (by omega) a5 isOpen_univ q10).2 g1 0 α1 β1 (nl _) ⟨rfl, c.2.2.2.2.1⟩).2
      (MulAut.conjNormal e) (MulAut.conjNormal (Q ⟨e, h4⟩)) _ (ProfiniteSurfaceGroupLocal.TowerChain.as_cont p π e) (ProfiniteSurfaceGroupLocal.TowerChain.as_cont p π1 _)
      (fun _ => Iff.rfl) (quotient_map_conjNormal₂ hQ ⟨e, h4⟩)).2 h5
  refine ⟨⟨⟨a1, a2, a3, a4, a5⟩, hW, h2.imp fun U h => ⟨h.1, fun e he _ => h.2 e he⟩, fun N hN => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨U, u1, u2⟩ := exists_le_nml_of_isOpen hN
    obtain ⟨EU, Γ1, E2, _, _, _, _, _, _, π1, Q, q, g1, α1, β1, hQ, c, c1⟩ := (lv U u2).1
    exact ⟨U, u1, u2, EU, Γ1, E2, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, hQ,
      (hCi hp Γ1 E2 π1 g1 _ _ c c1).2⟩
  · obtain ⟨-, l0, L, l1, l2⟩ := lv N hN
    have := Fact.mk l0
    obtain ⟨-, h1, h2, -⟩ := (hLv hp Γ E π g 0 α β _ ⟨a1, a2, a3, rfl, by omega, a5, h2, hW⟩ N hN.1).2.2.1 L l1
    rwa [← h1, ← h2]

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem

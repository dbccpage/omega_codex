import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.ConjugateTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.CentralLiftInfiniteIndex

namespace AbsoluteGrothendieck.LevelTreeComparison.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
theorem procyclic_conj_eq_conj_procyclic {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] (t a : F) : Cyc (t * a * t⁻¹) = cj t (Cyc a) := by
  ext z; rw [CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, mem_cj_iff]

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {n : ℕ}
  {x : Fin n → π.ker}
variable {N : Subgroup π.ker} (L : Lv x N)

theorem tw_false (hL : L.IsProPLevelWithTree π) (e : Fin L.k) :
    Cyc (L.G.y (Sum.inl (e, false))) = cj (L.G.t e)⁻¹ (Cyc (L.G.c e)) := by
  have h := hL.2.2.2.2.2.2.1.1.2.1 e
  have h2 : L.G.y (Sum.inl (e, false)) = (L.G.t e)⁻¹ * (L.G.c e)⁻¹ * (L.G.t e)⁻¹⁻¹ := by
    rw [MarkedGraphOfGroups.CuspidalGraphOfGroups.c, ← eq_inv_of_mul_eq_one_left h]; group
  rw [h2, procyclic_conj_eq_conj_procyclic, Cyc, Subgroup.zpowers_inv]; rfl

theorem preimage_flagGroup_mem_edges_union_cusps (hL : L.IsProPLevelWithTree π) (b : MarkedGraphOfGroups.GraphFlag L.k L.n1) (f : L.F1) : L.pre (cj f (Cyc (L.G.y b))) ∈ L.ed ∪ L.cu := by
  rcases b with ⟨e, _ | _⟩ | j
  · exact Or.inl ⟨e, f * (L.G.t e)⁻¹, by rw [tw_false L hL, cj_mul_left]⟩
  · exact Or.inl ⟨e, f, rfl⟩
  · obtain ⟨t, ht⟩ := hL.2.2.2.2.2.2.1.1.2.2 j
    exact Or.inr ⟨j, f * t, by rw [ht, procyclic_conj_eq_conj_procyclic, cj_mul_left]⟩

theorem tw_at (hp : p ≠ 2) (hL : L.IsProPLevelWithTree π) (v : Fin (L.G.r + 1)) {Y : Subgroup π.ker} (hY : Y ∈ L.ed ∪ L.cu)
    (h : Y ≤ L.pre (L.G.D v)) : ∃ b : MarkedGraphOfGroups.GraphFlag L.k L.n1, L.G.vx b = v ∧ ∃ d ∈ L.G.D v, Y = L.pre (cj d (Cyc (L.G.y b))) := by
  obtain ⟨-, hU, hP, -, -, hM, hG, hR, -⟩ := id hL
  rcases hY with ⟨e, f, rfl⟩ | ⟨j, f, rfl⟩
  · have h1 := (levelPreimage_le_iff L hU.2.1).1 h (mul_mul_inv_mem_conjSubgroup f (ProfiniteSurfaceGroupLocal.Tr.tr_self _))
    rcases hR.2.1 e v f⁻¹ _ (hG.2.1.1 e).1.1 (ProfiniteSurfaceGroupLocal.Tr.tr_self _) (by rwa [inv_inv]) with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact ⟨_, rfl, f, inv_mem_iff.1 h2, rfl⟩
    · refine ⟨_, rfl, f * L.G.t e, inv_mem_iff.1 (by rwa [mul_inv_rev]), ?_⟩
      rw [tw_false L hL, cj_mul_left, cj_cj_inv₂]
  · obtain ⟨t, ht⟩ := hG.1.2.2 j
    have h1 := (levelPreimage_le_iff L hU.2.1).1 h (mul_mul_inv_mem_conjSubgroup f (ProfiniteSurfaceGroupLocal.Tr.tr_self _))
    obtain ⟨rfl, h2⟩ := hR.2.2.2 j v (t * f⁻¹) (t * L.y j * t⁻¹)
      (fun k => (ProfiniteSurfaceGroupLocal.Tr.mal_bot_of_markSys hp hP hM).1 j (by simpa using k)) (ht ▸ ProfiniteSurfaceGroupLocal.Tr.tr_self _)
      (by simpa [mul_assoc] using h1)
    exact ⟨_, rfl, (t * f⁻¹)⁻¹, inv_mem h2, by rw [ht, procyclic_conj_eq_conj_procyclic, ← cj_mul_left]; simp⟩

def preimageProjection (D : Subgroup L.F1) : L.pre D →* D :=
  (L.q.comp (Subgroup.inclusion (pre_leN L D))).codRestrict D fun u => (mem_pre' L ⟨u, pre_leN L D u.2⟩).1 u.2

theorem vertexMarkedQuotient_preimageProjection (hp : p ≠ 2) (hπ : Continuous π) (hL : L.IsProPLevelWithTree π) (hF : L.ed ∪ L.cu = LevelFlags π x N) (v : Fin (L.G.r + 1))
    [CompactSpace (L.G.D v)] {EU : Subgroup E}
    (cl : IsClosed (L.pre (L.G.D v) : Set π.ker)) (nV : N ⊓ nz (L.pre (L.G.D v)) = L.pre (L.G.D v))
    (tr : ∀ (e : E), ∀ Y ∈ LevelFlags π x N, cE π e Y ∈ LevelFlags π x (cE π e N)) (nF : ∀ Y ∈ LevelFlags π x N, N ⊓ nz Y = Y)
    (eo : IsOpen (EU : Set E)) (em : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ N) (en : EU ≤ MarkedGraphOfGroups.ExtensionNormaliser π N)
    (no : IsOpen (MarkedGraphOfGroups.ExtensionNormaliser π N : Set E)) :
    vertexMarkedQuotient x N (L.pre (L.G.D v)) (preimageProjection L (L.G.D v)) (L.G.gv v) (L.G.z v)
      (fun c : Fin (L.G.nv v) => L.pre (Cyc (L.G.z v c : L.F1))) EU := by
  obtain ⟨-, hU, hP, -, -, -, hG, -, -⟩ := id hL
  obtain ⟨d1, d2, d3⟩ := hG.1.1 v
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have : CompactSpace (L.pre (L.G.D v)) := isCompact_iff_compactSpace.1 cl.isCompact
  have hPD := ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hP (L.G.D v)
  have qc : Continuous (preimageProjection L (L.G.D v)) := (hU.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have qs : Function.Surjective (preimageProjection L (L.G.D v)) := fun w => by
    obtain ⟨u, hu⟩ := hU.2.1 w
    exact ⟨⟨u, (mem_pre' L u).2 (hu ▸ w.2)⟩, Subtype.ext hu⟩
  have ker : ∀ d : L.pre (L.G.D v), preimageProjection L (L.G.D v) d = 1 ↔ (d : π.ker) ∈ Op p N := fun d =>
    Subtype.ext_iff.trans (mem_proPResidual_iff_map_eq_one hU ⟨d, pre_leN L _ d.2⟩).symm
  have hm : ∀ (c : Fin (L.G.nv v)) (d : L.pre (L.G.D v)), (d : π.ker) ∈ L.pre (Cyc (L.G.z v c : L.F1)) ↔
      preimageProjection L (L.G.D v) d ∈ Cyc (L.G.z v c) := fun c d => by
    have h := CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_map (L.G.D v).subtype continuous_subtype_val (L.G.z v c)
    rw [← Subgroup.mem_map_iff_mem (L.G.D v).subtype_injective, ← h]
    exact mem_pre' L ⟨d, pre_leN L _ d.2⟩
  refine ⟨hπ, qc, qs, ker, hPD, ⟨_, _, d2⟩, fun c => ⟨?_, levelPreimage_mono L (Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.2 (L.G.z v c).2) d1), hm c⟩, fun Y hY hV => ?_, tw_rk qc qs ker d2, cl, nV,
    proPResidual_le_levelPreimage L hU _, tr, nF, eo, em, en, no⟩
  · obtain ⟨d, -, h⟩ := d3 c
    rw [h, procyclic_conj_eq_conj_procyclic, ← hF]; exact preimage_flagGroup_mem_edges_union_cusps L hL _ _
  · refine existsUnique_of_exists_of_unique ?_ ?_
    · obtain ⟨b, hb, d, hd, rfl⟩ := tw_at L hp hL v (hF ▸ hY) hV
      obtain ⟨d0, hd0, h⟩ := d3 ((L.G.ev v).symm ⟨b, hb⟩)
      obtain ⟨u, hu⟩ := hU.2.1 (d * d0⁻¹)
      refine ⟨(L.G.ev v).symm ⟨b, hb⟩, u, (mem_pre' L u).2 (hu ▸ mul_mem hd (inv_mem hd0)), ?_⟩
      rw [← pre_cj_q_eq_cj_pre, hu, h, procyclic_conj_eq_conj_procyclic, Equiv.apply_symm_apply, cj_mul_left, cj_inv_cj₂]
    · rintro c c' ⟨a, ha, h⟩ ⟨a', ha', h'⟩
      refine ((ProfiniteSurfaceGroupLocal.Tr.mal_bot_of_markSys hp hPD d2).2 c c' (preimageProjection L _ (⟨a', ha'⟩⁻¹ * ⟨a, ha⟩)) fun w hw => ?_).1
      obtain ⟨u, rfl⟩ := qs w
      have h1 := mul_mul_inv_mem_conjSubgroup a ((hm c u).2 hw)
      rw [← h, h', mem_cj_iff] at h1
      rw [sup_bot_eq, ← map_inv, ← map_mul, ← map_mul, ← hm]
      simpa [mul_assoc] using h1

end
end AbsoluteGrothendieck.LevelTreeComparison.Tw

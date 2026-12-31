import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.Rigidity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.OpenSubgroupClasses.ProcyclicSubgroups

namespace AbsoluteGrothendieck.LevelTreeComparison.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters MulAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {x : Fin n → F} {G : CuspidalGraphOfGroups F k n}

theorem cyc_flag_le_vertexGroup (hc : ∀ v, IsClosed (G.D v : Set F)) (b : GraphFlag k n) : Cyc (G.y b) ≤ G.D (G.vx b) :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G.hy b)) (hc _)

theorem flag_groups_malnormal_at_vertex (hp : p ≠ 2) (hP : ProP p F) (hS : G.Str p x) (b : GraphFlag k n) : G.y b ≠ 1 ∧
    ∀ (b' : GraphFlag k n) (s d : F), G.vx b' = G.vx b → s ∈ G.D (G.vx b) → d ≠ 1 → d ∈ Cyc (G.y b) →
      s * d * s⁻¹ ∈ Cyc (G.y b') → b = b' ∧ s ∈ Cyc (G.y b) := by
  obtain ⟨hcl, hM, hz⟩ := hS.1 (G.vx b)
  have : CompactSpace (G.D (G.vx b)) := isCompact_iff_compactSpace.1 hcl.isCompact
  obtain ⟨hmax, -, hmal⟩ := cuspDifferenceLowersWeight_holds₂ p hp _ _ _ _ _ _ (ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hP _) hM
  choose dd hdd hz using hz
  obtain ⟨j, hj⟩ := (G.ev (G.vx b)).surjective ⟨b, rfl⟩
  have hj1 : (G.ev (G.vx b) j).1 = b := congrArg Subtype.val hj
  refine ⟨fun h => (hmax j).1 (Subtype.ext ?_), fun b' s d hb hs hd hdb hsd => ?_⟩
  · have h1 := grp_self (G.z (G.vx b) j : F)
    rw [hz, hj1, h, mul_one, mul_inv_cancel, Cyc, Subgroup.zpowers_one_eq_bot] at h1
    exact Subgroup.topologicalClosure_minimal ⊥ le_rfl (by rw [Subgroup.coe_bot]; exact isClosed_singleton) h1
  obtain ⟨j', hj'⟩ := (G.ev (G.vx b)).surjective ⟨b', hb⟩
  have hj2 : (G.ev (G.vx b) j').1 = b' := congrArg Subtype.val hj'
  have hdD := cyc_flag_le_vertexGroup (fun v => (hS.1 v).1) b hdb
  obtain ⟨h1, h2⟩ := hmal j j' ⟨dd j' * s * (dd j)⁻¹, mul_mem (mul_mem (hdd _) hs) (inv_mem (hdd _))⟩
    ⟨dd j * d * (dd j)⁻¹, mul_mem (mul_mem (hdd _) hdD) (inv_mem (hdd _))⟩
    (fun h => hd (conj_eq_one_iff.1 (congrArg Subtype.val h)))
    ((mem_cyc_iff_coe_mem_cyc _ _).2 (by rw [hz, hj1]; exact pt_conj_mem _ hdb))
    ((mem_cyc_iff_coe_mem_cyc _ _).2 (by
      rw [hz, hj2]
      convert pt_conj_mem (dd j') hsd using 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group))
  subst h1
  have h3 := (mem_cyc_iff_coe_mem_cyc _ _).1 h2
  rw [hz, hj1, mem_cyc_conj_iff_inv_conj_mem] at h3
  exact ⟨hj1.symm.trans hj2, by simpa [mul_assoc] using h3⟩

def halfEdgeConjugator (G : CuspidalGraphOfGroups F k n) (e : Fin k) (b : Bool) : F := cond b 1 (G.t e)

theorem cyc_inv_eq₂ (a : F) : Cyc a⁻¹ = Cyc a := by rw [Cyc, Subgroup.zpowers_inv, Cyc]

theorem mem_cyc_edge_iff_halfEdge (h : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    (e : Fin k) (b : Bool) (a : F) :
    a ∈ Cyc (G.c e) ↔ (halfEdgeConjugator G e b)⁻¹ * a * halfEdgeConjugator G e b ∈ Cyc (G.y (Sum.inl (e, b))) := by
  cases b
  · rw [← mem_cyc_conj_iff_inv_conj_mem]
    show _ ↔ a ∈ Cyc (G.t e * _ * (G.t e)⁻¹)
    rw [eq_inv_of_mul_eq_one_left (h e), cyc_inv_eq₂, CuspidalGraphOfGroups.c]
  · simp [halfEdgeConjugator, CuspidalGraphOfGroups.c]

end
end AbsoluteGrothendieck.LevelTreeComparison.Gd

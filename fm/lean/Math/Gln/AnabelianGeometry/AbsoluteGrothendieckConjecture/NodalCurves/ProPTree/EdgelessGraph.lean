import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.MaximalProcyclic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.CentralLiftInfiniteIndex

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ MulAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {x : Fin n → F}

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem pt_alone {G : CuspidalGraphOfGroups F k n} (hC : G.Conn p) (v : Fin (G.r + 1)) (h : ∀ e, G.vo e ≠ v ∧ G.vt e ≠ v)
    (w : Fin (G.r + 1)) : w = v := by
  have h1 := hC (fun u _ => if u = v then 1 else 0) (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => rfl)
    (fun e _ => by simp only [(h e).1, (h e).2, if_false]) v w 1 1
  by_contra hne
  simp [hne] at h1

theorem pt_tree {G : CuspidalGraphOfGroups F k n} (hP : ProP p F) (hS : G.Str p x) (hC : G.Conn p) (hR : G.Pres p) (e0 : Fin k) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : CompactSpace V) (_ : T2Space V) (_ : TotallyDisconnectedSpace V)
      (_ : MulAction F V) (_ : ContinuousSMul F V) (o t : procyclicCosetSpace G.c → V) (w : Fin (G.r + 1) → V),
      isProfiniteTreeModP p G.c V o t ∧ (∀ v : Fin (G.r + 1), stabilizer F (w v) = G.D v) ∧
      (∀ a : V, ∃ (v : Fin (G.r + 1)) (f : F), f • w v = a) ∧
      (∀ (v v' : Fin (G.r + 1)) (f : F), f • w v = w v' → v = v') ∧
      ∀ e : Fin k, o (baseEdge G.c e) = G.t e • w (G.vo e) ∧ t (baseEdge G.c e) = w (G.vt e) := by
  refine pt_main p F (G.r + 1) k G.D G.vo G.vt (fun e => G.y (Sum.inl (e, false))) G.c G.t
    (fun e => G.hy _) (fun e => G.hy _) hP (fun v => (hS.1 v).1) hS.2.1 (fun v => ?_) hC ?_
  · by_contra hno
    push Not at hno
    exact (hno e0).1 (pt_alone hC v hno _)
  · intro P _ _ hp φ s hφ hc
    obtain ⟨a, ⟨h1, -, h3⟩, -⟩ := hR P hp φ s hφ hc
    exact ⟨a.1, a.2, h1, h3.1, h3.2⟩

theorem conj_vertex_group_not_le_procyclic {G : CuspidalGraphOfGroups F k n} (hp : p ≠ 2) (hP : ProP p F) (hS : G.Str p x) (v : Fin (G.r + 1)) (s c : F)
    (h : ∀ d ∈ G.D v, s * d * s⁻¹ ∈ Cyc c) : False := by
  obtain ⟨hcl, hM, -⟩ := hS.1 v
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hcl.isCompact
  refine markSys_noncommutative hp (ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hP _) hM fun a b => Subtype.ext ?_
  have h1 := grp_cyc_comm (h _ a.2) (h _ b.2)
  have h2 : s * ((a : F) * b) * s⁻¹ = s * ((b : F) * a) * s⁻¹ := by
    convert h1 using 1 <;> group
  exact mul_left_cancel (mul_right_cancel h2)

omit [T2Space F] in
theorem pt_rig_zero {G : CuspidalGraphOfGroups F 0 n} (hS : G.Str p x) (hC : G.Conn p) : G.Rig := by
  classical
  have h1 : ∀ v w : Fin (G.r + 1), v = w := fun v w => pt_alone hC w (fun e => e.elim0) v
  have h2 : ∀ (v : Fin (G.r + 1)) (f : F), f ∈ G.D v := by
    intro v f
    by_contra hf
    obtain ⟨W, hWo, hDW, hfW⟩ := pt_sep (G.D v) (hS.1 v).1 f hf
    have h3 := hC (fun _ g => if g ∈ W then 1 else 0) (fun _ => pt_chi_lc p W hWo)
      (fun u g d hd => by simp only [W.mul_mem_cancel_right (hDW (h1 u v ▸ hd))]) (fun e => e.elim0) v v f 1
    simp [hfW, W.one_mem] at h3
  exact ⟨fun v w f _ => ⟨h1 v w, h2 w f⟩, fun e => e.elim0, fun e => e.elim0,
    fun j v f _ _ _ _ => ⟨h1 _ _, h2 v f⟩⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt

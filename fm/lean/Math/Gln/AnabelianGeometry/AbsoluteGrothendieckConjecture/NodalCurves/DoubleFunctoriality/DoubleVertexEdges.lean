import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleGraphOfGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleGenerators

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

section
variable {p : ℕ} [Fact p.Prime]
  {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
  {k n G0 : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} {A B : Fin G0 → (⊤ : Subgroup D)} {i i' : F →* D}
  {r : D →* F} {t : Fin n → D} {c0 : Fin n}

theorem fn_flag_at (hC : G.Conn p) (hn : 1 ≤ n) (a : Fin (G.r + 1)) : ∃ b, G.vx b = a := by
  by_contra hne
  push Not at hne
  have h := hC (fun v _ => if v = a then (1 : ZMod p) else 0) (fun _ => IsLocallyConstant.const _)
    (fun _ _ _ _ => rfl) (fun e _ => by
      simp only [CuspidalGraphOfGroups.vo, CuspidalGraphOfGroups.vt, hne, if_false]) a (G.vx (Sum.inr ⟨0, hn⟩)) 1 1
  simp only [hne, if_true, if_false] at h
  exact one_ne_zero h

theorem doubleGraph_exists_edge_at_vertex (hC : G.Conn p) (hn : 1 ≤ n) (v : Fin (G.r + 1 + (G.r + 1))) :
    ∃ E : Fin (k + k + n), doubleGraphEdgeOrigin G E = v ∨ doubleGraphEdgeTarget G E = v := by
  induction v using Fin.addCases with
  | left a =>
    obtain ⟨b, hb⟩ := fn_flag_at hC hn a
    rcases b with ⟨e, _ | _⟩ | j
    · exact ⟨Fin.castAdd n (Fin.castAdd k e), Or.inl (by simp only [doubleGraphEdgeOrigin, Fin.append_left, CuspidalGraphOfGroups.vo, hb])⟩
    · exact ⟨Fin.castAdd n (Fin.castAdd k e), Or.inr (by simp only [doubleGraphEdgeTarget, Fin.append_left, CuspidalGraphOfGroups.vt, hb])⟩
    · exact ⟨Fin.natAdd (k + k) j, Or.inl (by simp only [doubleGraphEdgeOrigin, Fin.append_right, hb])⟩
  | right a =>
    obtain ⟨b, hb⟩ := fn_flag_at hC hn a
    rcases b with ⟨e, _ | _⟩ | j
    · exact ⟨Fin.castAdd n (Fin.natAdd k e),
        Or.inl (by simp only [doubleGraphEdgeOrigin, Fin.append_left, Fin.append_right, CuspidalGraphOfGroups.vo, hb])⟩
    · exact ⟨Fin.castAdd n (Fin.natAdd k e),
        Or.inr (by simp only [doubleGraphEdgeTarget, Fin.append_left, Fin.append_right, CuspidalGraphOfGroups.vt, hb])⟩
    · exact ⟨Fin.natAdd (k + k) j, Or.inr (by simp only [doubleGraphEdgeTarget, Fin.append_right, hb])⟩

theorem isClosed_doubleVertexGroup (hi : Continuous i) (hi' : Continuous i')
    (hcl : ∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F)) (v : Fin (G.r + 1 + (G.r + 1))) :
    IsClosed (doubleVertexGroup G i i' v : Set D) := by
  induction v using Fin.addCases with
  | left a => rw [doubleVertexGroup_castAdd, Subgroup.coe_map]; exact ((hcl a).isCompact.image hi).isClosed
  | right a => rw [doubleVertexGroup_natAdd, Subgroup.coe_map]; exact ((hcl a).isCompact.image hi').isClosed
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn

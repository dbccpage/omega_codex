import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.Main

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section

theorem presentation_graph_connected : Con_Cut := by
  classical
  intro F _ _ _ _ _ _ k n S A x hn hS hP
  have hOk : S.IsStableConnectedWithLeg := by
    refine ⟨hn, fun v => (hS.1 v).2.1, fun B h0 hB v => ?_⟩
    have hl : ∀ v : Fin (S.r + 1), IsLocallyConstant (1 : A.D v →* Multiplicative (ZMod 2)) :=
      fun v => IsLocallyConstant.const 1
    have key := (hP (Multiplicative (ZMod 2)) (fun _ => 1) (fun _ => 1) hl fun e => by simp).unique
      (y₁ := (1, fun _ => 1)) (y₂ := (1, fun w => if w ∈ B then 1 else Multiplicative.ofAdd 1))
      ⟨IsLocallyConstant.const 1, rfl, fun v d => by simp, fun e => by simp⟩
      ⟨IsLocallyConstant.const 1, if_pos h0, fun v d => by simp, fun e => by
        have h := hB e
        change (1 : Multiplicative (ZMod 2)) = (if S.vt e ∈ B then 1 else Multiplicative.ofAdd 1) * 1 *
          (if S.vo e ∈ B then 1 else Multiplicative.ofAdd 1)⁻¹
        by_cases h1 : S.vo e ∈ B
        · rw [if_pos h1, if_pos (h.1 h1)]; simp
        · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]; simp⟩
    by_contra hv
    have := congrFun (congrArg Prod.snd key) v
    simp only [if_neg hv] at this
    exact absurd this (by decide)
  exact ⟨hOk, NodalDataConverse.one_le_vertex_valence hOk⟩

theorem loop_element_not_mem_vertex_group {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} (G : CuspidalGraphOfGroups F k n)
    (hP : PresAll G) (e : Fin k) (h : G.vo e = G.vt e) : G.t e ∉ G.D (G.vt e) := by
  intro ht
  obtain ⟨a, ⟨-, -, h1, h2⟩, -⟩ := hP (Multiplicative (ZMod 2)) (fun _ => 1) (fun _ => Multiplicative.ofAdd 1)
    (fun v => IsLocallyConstant.const 1) fun e => by simp
  have h3 := (h1 _ ⟨_, ht⟩).symm.trans (h2 e)
  rw [h, mul_left_inj, mul_right_inj] at h3
  exact absurd (show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 from h3) (by decide)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups

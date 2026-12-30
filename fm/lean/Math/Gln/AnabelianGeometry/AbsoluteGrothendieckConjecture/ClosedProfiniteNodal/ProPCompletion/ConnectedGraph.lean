import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.MaximalProPQuotient.GraphConnected
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.Main

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section

theorem one_le_nv_of_ok0 {k n : ℕ} {S : NodalGraphShape k n} (h : IsStableConnectedShape S) (v : Fin (S.r + 1)) : 1 ≤ S.nv v := by
  by_contra hv
  have h0 : S.nv v = 0 := by omega
  have hb : ∀ b : GraphFlag k n, S.vx b ≠ v := fun b hb => by
    have := (S.ev v).symm ⟨b, hb⟩
    rw [h0] at this
    exact this.elim0
  by_cases h1 : v = 0
  · have := h.2.2 {w | w = v} h1.symm (fun e => iff_of_false (hb _) (hb _)) (S.vx (Sum.inl (⟨0, h.1⟩, true)))
    exact hb _ this
  · exact h.2.2 {w | w ≠ v} (Ne.symm h1) (fun e => iff_of_true (hb _) (hb _)) v rfl

theorem presentation_graph_connected₂ : Con_Cut := by
  classical
  intro F _ _ _ _ _ _ k n S A x hn hk hS hP
  have hOk : IsStableConnectedShape S := by
    refine ⟨hk, fun v => (hS.1 v).2.1, fun B h0 hB v => ?_⟩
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
  exact ⟨hOk, one_le_nv_of_ok0 hOk⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem

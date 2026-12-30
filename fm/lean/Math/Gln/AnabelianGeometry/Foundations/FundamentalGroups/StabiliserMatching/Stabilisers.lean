import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.OneSide

noncomputable section

namespace PadicSections
namespace G
namespace StabilizerMatching

open B FrattiniFrame LabelledGroupData LevelPointProjections InverseLimitStatements CurveSequenceStatements LabelMonotonicity

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem k1_of (hU : @CurveSequenceStatements.TowerExhaustedByLevels p l m b n s Q _) (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) :
    @CurveSequenceStatements.FirstAuxiliaryGroupStatement p l m b n s Q _ := by
  intro c c' z z' al hN hC hN' hC' hCmp N i V V' hV hV'
  constructor
  · intro W hW
    exact StabilizerMatchingLevels.side hU hOp c c' z z' al hN' hC' N i V V' hV hV' (fun N' => by
      obtain ⟨e, he, hc⟩ := hCmp N'
      exact ⟨e, fun H hH => (he.1 i H).1 hH, fun g => hc g⟩) W hW
  · intro W' hW'
    obtain ⟨W, hW, hWs⟩ := StabilizerMatchingLevels.side hU hOp c' c z' z al.symm hN hC N i V' V hV' hV
      (fun N' => by
        obtain ⟨e, he, hc⟩ := hCmp N'
        refine ⟨e.symm, fun H hH => ?_, fun g => ?_⟩
        · apply (he.1 i (H.map e.symm.toMonoidHom)).2
          have hid : (H.map e.symm.toMonoidHom).map e.toMonoidHom = H := by
            ext x
            rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulEquiv.symm_symm,
              MulEquiv.apply_symm_apply]
          rw [hid]
          exact hH
        · rw [MulEquiv.symm_apply_eq]
          have h := hc (al.symm g)
          rw [ContinuousMulEquiv.apply_symm_apply] at h
          exact h.symm) W' hW'
    refine ⟨W, hW, ?_⟩
    rw [← hWs]
    ext x
    rw [Subgroup.mem_map_equiv (f := al.toMulEquiv), Subgroup.mem_map_equiv (f := al.symm.toMulEquiv)]
    have e : (al.symm.toMulEquiv).symm (al.toMulEquiv.symm x) = x := al.apply_symm_apply x
    rw [e]

end StabilizerMatching
end G
end PadicSections

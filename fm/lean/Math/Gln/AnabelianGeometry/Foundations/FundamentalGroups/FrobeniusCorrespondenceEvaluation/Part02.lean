import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.Statement

noncomputable section

namespace PadicSections
namespace G

theorem cLStarB2_holds : PartnerPairsApproximate := by
  intro p l _ K _ D e1 t m b g x hgx N hN w S hS
  have hmem := Set.mem_iInter₂.mp hgx S hS
  have hfd : FiniteDimensional (RatFunc (ZMod p))
      (IntermediateField.adjoin (RatFunc (ZMod p)) ({w} : Set (HE.RatFuncZModClosure p))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral w)
  have hF := IntermediateField.fixingSubgroup_isOpen
    (IntermediateField.adjoin (RatFunc (ZMod p)) ({w} : Set (HE.RatFuncZModClosure p)))
  have hV : IsOpen ((fun y : HE.RatFuncZModGaloisGroup p => x⁻¹ * y) ⁻¹'
      ((IntermediateField.adjoin (RatFunc (ZMod p)) ({w} : Set (HE.RatFuncZModClosure p))).fixingSubgroup :
        Set (HE.RatFuncZModGaloisGroup p))) :=
    hF.preimage (continuous_const_mul _)
  have hU : IsOpen ((fun h : HE.GK K => g⁻¹ * h) ⁻¹' (N : Set (HE.GK K))) :=
    hN.preimage (continuous_const_mul _)
  obtain ⟨q, ⟨hq1, hq2⟩, hqH, hqF, u, hu, hbu, n, hpart⟩ :=
    mem_closure_iff.mp hmem _ (hU.prod hV) ⟨by simp [N.one_mem], by simp⟩
  refine ⟨q.1, q.2, u, n, hqH, hqF, hu, hbu, hpart, hq1, ?_⟩
  have h2 : (x⁻¹ * q.2) ∈
      (IntermediateField.adjoin (RatFunc (ZMod p)) ({w} : Set (HE.RatFuncZModClosure p))).fixingSubgroup := hq2
  rw [IntermediateField.mem_fixingSubgroup_iff] at h2
  have h3 := h2 w (IntermediateField.subset_adjoin _ _ (Set.mem_singleton w))
  have h4 := congrArg x h3
  simpa using h4

end G
end PadicSections

end

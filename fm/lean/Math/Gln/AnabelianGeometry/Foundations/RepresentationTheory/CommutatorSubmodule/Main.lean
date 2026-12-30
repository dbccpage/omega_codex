import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.RankOneCase
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.RankTwoCase
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.TrivialOnQuotient
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.MatrixTrace
import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.Main

noncomputable section

open Matrix

namespace PadicSections
namespace G
namespace Hzk

theorem range_submoduleCoordEmbedding {W : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] {r : ℕ}
    (N : Submodule W (Fin r → W)) : LinearMap.range (SubmoduleCoordEmbedding N) = N := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩; exact submoduleCoordEmbedding_mem N v
  · intro hy; exact submoduleCoordEmbedding_surj N y hy

theorem group_algebra_trace_of (hKc3 : NonscalarKernelOverFractionField) : GroupAlgebraTraceStatement := by
  intro p _ W W0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ϖ hϖ Mo _ HH _ _ _ _ _ ia r s Rt Ru G _ _ PP _ ch la pi
    hRtc hpic hchc hlac hSL io hio hioR ρ hρ hLev
  haveI := isTopologicalRing_coefficient_ring p W
  haveI := compactSpace_coefficient_ring p W
  haveI := t2Space_of_wRing p W
  have hNcl : IsClosed (N0M Rt : Set (Fin r → W)) := by
    have := isClosed_range_linearMap_pi_fin (SubmoduleCoordEmbedding (N0M Rt))
    rwa [range_submoduleCoordEmbedding] at this
  have hρN := rep_apply_mem_commutator_submodule Rt ρ ch hρ
  let K' : Subgroup HH :=
    { carrier := {h | pi h = 1 ∧ ∀ g, ch g (ia h) = 1}
      one_mem' := ⟨by simp, fun g => by simp⟩
      mul_mem' := by
        rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        exact ⟨by rw [map_mul, ha1, hb1, one_mul], fun g => by rw [map_mul, map_mul, ha2, hb2, one_mul]⟩
      inv_mem' := by
        rintro a ⟨ha1, ha2⟩
        exact ⟨by rw [map_inv, ha1, inv_one], fun g => by
          have h := congrArg (ch g) (map_mul ia a⁻¹ a)
          rw [inv_mul_cancel, map_one, map_one, map_mul, ha2, mul_one] at h
          exact h.symm⟩ }
  have hchk : ∀ k ∈ ClosedCommutator HH, ∀ g, ch g (ia k) = 1 := fun k hk g =>
    character_eq_one_of_mem_closedCommutator ia (ch g) (hchc g) k hk
  have hlak : ∀ k ∈ ClosedCommutator HH, ∀ P, la P (ia k) = 1 := fun k hk P =>
    character_eq_one_of_mem_closedCommutator ia (la P) (hlac P) k hk
  have hcomm : ∀ k ∈ (ClosedCommutator HH : Set HH), ∀ g x,
      ρ g ((Rt (ia k)).mulVec x) = (Rt (ia k)).mulVec (ρ g x) := by
    intro k hk g x
    rw [hρ, hchk k hk g, Units.val_one, one_smul]
  have S1 := restrictedRep_stable_submodule_fin_one ϖ hϖ ia Rt ρ hρN (K' : Set HH) (ClosedCommutator HH : Set HH) hcomm
    (fun E' hN' hS => hLev 1 le_rfl E' hN' (fun h hp hc m hm => hS h ⟨hp, hc⟩ m hm))
  have S2 := restrictedRep_stable_submodule_fin_two ϖ hϖ ia Rt ρ hρN (K' : Set HH) (ClosedCommutator HH : Set HH) hcomm
    (fun E' hN' hS => hLev 2 (by norm_num) E' hN' (fun h hp hc m hm => hS h ⟨hp, hc⟩ m hm))
  obtain ⟨k, hkGa, hrk, hns⟩ := hKc3 p W W0 HH (SubmodulePidRank (N0M Rt)) (RestrictedGroupRep Rt ia) pi
    (continuous_restrictedGroupRep_entry Rt ia hRtc) hpic hSL K' (fun k hk => hk.1) S1 (fun c hc => S2 c hc)
  refine ⟨k, hns, hlak k hkGa, fun B => ?_⟩
  rw [map_mul]
  exact matrix_trace_mul_eq_of_intertwining (N0M Rt) io hio (Ru B) (Ru (ia k)) (Rt B) (Rt (ia k)) (hioR B) (hioR (ia k))
    (mulVec_mem_commutator_submodule Rt B) (mulVec_sub_mem_of_mem_closedCommutator ia Rt hNcl hRtc k hkGa) (mulVec_eq_self_of_restrictedGroupRep_eq_one Rt ia k hrk)

theorem groupAlgebraTraceStatement_holds : GroupAlgebraTraceStatement := group_algebra_trace_of nonscalarKernelOverFractionField_holds

end Hzk
end G
end PadicSections

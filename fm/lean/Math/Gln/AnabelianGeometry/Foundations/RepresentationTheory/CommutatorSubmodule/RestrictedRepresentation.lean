import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.SubmoduleBasis

noncomputable section

open Matrix

namespace PadicSections
namespace G
namespace Hzk

section
variable {Mo W : Type} [Monoid Mo] [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] {r : ℕ}
  (Rt : Mo →* Matrix (Fin r) (Fin r) W)

def RestrictedMonoidRep : Mo →* Matrix (Fin (SubmodulePidRank (N0M Rt))) (Fin (SubmodulePidRank (N0M Rt))) W where
  toFun B := RestrictedEndMatrix (N0M Rt) (Matrix.toLin' (Rt B))
    (fun y hy => by simpa using mulVec_mem_commutator_submodule Rt B y hy)
  map_one' := by
    apply restrictedEndMatrix_uniq
    intro v
    simp
  map_mul' B C := by
    apply restrictedEndMatrix_uniq
    intro v
    rw [← Matrix.mulVec_mulVec, restrictedEndMatrix_spec, restrictedEndMatrix_spec]
    simp [Matrix.mulVec_mulVec]

theorem coordEmbedding_restrictedRep_mulVec (B : Mo) (v) :
    SubmoduleCoordEmbedding (N0M Rt) ((RestrictedMonoidRep Rt B).mulVec v) =
      (Rt B).mulVec (SubmoduleCoordEmbedding (N0M Rt) v) := by
  change SubmoduleCoordEmbedding (N0M Rt) ((RestrictedEndMatrix (N0M Rt) (Matrix.toLin' (Rt B)) _).mulVec v) = _
  rw [restrictedEndMatrix_spec]
  simp

variable {HH : Type} [Group HH] (ia : HH →* Mo)

def RestrictedGroupRep : HH →* Matrix.GeneralLinearGroup (Fin (SubmodulePidRank (N0M Rt))) W :=
  ((RestrictedMonoidRep Rt).comp ia).toHomUnits

theorem coe_restrictedGroupRep (h : HH) :
    (↑(RestrictedGroupRep Rt ia h) : Matrix (Fin (SubmodulePidRank (N0M Rt))) (Fin (SubmodulePidRank (N0M Rt))) W) =
      RestrictedMonoidRep Rt (ia h) := rfl

theorem mulVec_eq_self_of_restrictedGroupRep_eq_one (k : HH) (hk : RestrictedGroupRep Rt ia k = 1) :
    ∀ y ∈ N0M Rt, (Rt (ia k)).mulVec y = y := by
  intro y hy
  obtain ⟨v, rfl⟩ := submoduleCoordEmbedding_surj (N0M Rt) y hy
  rw [← coordEmbedding_restrictedRep_mulVec, ← coe_restrictedGroupRep, hk]
  simp

theorem continuous_restrictedGroupRep_entry [TopologicalSpace HH] [TopologicalSpace W] [IsTopologicalRing W]
    [CompactSpace W] [T2Space W] (hc : ∀ i j, Continuous fun h => Rt (ia h) i j) :
    ∀ i j, Continuous fun h =>
      (↑(RestrictedGroupRep Rt ia h) : Matrix (Fin (SubmodulePidRank (N0M Rt))) (Fin (SubmodulePidRank (N0M Rt))) W) i j := by
  intro i j
  have emb := isClosedEmbedding_of_injective_linearMap (SubmoduleCoordEmbedding (N0M Rt)) (submoduleCoordEmbedding_inj (N0M Rt))
  have hf : Continuous fun h => (RestrictedMonoidRep Rt (ia h)).mulVec (Pi.single j 1) := by
    rw [emb.isEmbedding.continuous_iff]
    have : (SubmoduleCoordEmbedding (N0M Rt)) ∘ (fun h => (RestrictedMonoidRep Rt (ia h)).mulVec (Pi.single j 1)) =
        fun h => (Rt (ia h)).mulVec (SubmoduleCoordEmbedding (N0M Rt) (Pi.single j 1)) := by
      funext h; exact coordEmbedding_restrictedRep_mulVec Rt (ia h) _
    rw [this]
    exact (continuous_matrix hc).matrix_mulVec continuous_const
  have e : (fun h => (↑(RestrictedGroupRep Rt ia h) : Matrix (Fin (SubmodulePidRank (N0M Rt))) (Fin (SubmodulePidRank (N0M Rt))) W) i j) =
      fun h => ((RestrictedMonoidRep Rt (ia h)).mulVec (Pi.single j 1)) i := by
    funext h; rw [coe_restrictedGroupRep, Matrix.mulVec_single_one]; rfl
  rw [e]
  exact (continuous_apply i).comp hf

end

end Hzk
end G
end PadicSections

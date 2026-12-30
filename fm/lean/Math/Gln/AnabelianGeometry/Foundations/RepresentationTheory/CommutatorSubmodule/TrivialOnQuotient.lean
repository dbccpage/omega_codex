import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.SubmoduleBasis

noncomputable section

open Matrix

namespace PadicSections
namespace G
namespace Hzk

section
variable {Mo W : Type} [Monoid Mo] [CommRing W] [TopologicalSpace W]
  {HH : Type} [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH] (ia : HH →* Mo)

theorem character_eq_one_of_mem_closedCommutator [T2Space W] (f : Mo →* Wˣ) (hf : Continuous fun h => ((f (ia h) : Wˣ) : W)) :
    ∀ k ∈ ClosedCommutator HH, f (ia k) = 1 := by
  have hcl : IsClosed ((f.comp ia).ker : Set HH) := by
    have : ((f.comp ia).ker : Set HH) = (fun h => ((f (ia h) : Wˣ) : W)) ⁻¹' {1} := by
      ext h; simp [MonoidHom.mem_ker, Units.val_eq_one]
    rw [this]
    exact isClosed_singleton.preimage hf
  have hle : commutator HH ≤ (f.comp ia).ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def]
    simp only [map_mul, map_inv, MonoidHom.comp_apply]
    rw [mul_right_comm (f (ia a)), mul_inv_cancel, one_mul, mul_inv_cancel]
  intro k hk
  have := Subgroup.topologicalClosure_minimal _ hle hcl hk
  simpa [MonoidHom.mem_ker] using this

variable {r : ℕ} (Rt : Mo →* Matrix (Fin r) (Fin r) W)

theorem mulVec_mulVec_inv_cancel (a : HH) (x : Fin r → W) :
    (Rt (ia a)).mulVec ((Rt (ia a⁻¹)).mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
    Matrix.one_mulVec]

def TrivialOnQuotientSubgroup : Subgroup HH where
  carrier := {h | ∀ x, (Rt (ia h)).mulVec x - x ∈ N0M Rt}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    have e : (Rt (ia (a * b))).mulVec x - x =
        (Rt (ia a)).mulVec ((Rt (ia b)).mulVec x - x) + ((Rt (ia a)).mulVec x - x) := by
      rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
    rw [e]
    exact add_mem (mulVec_mem_commutator_submodule Rt _ _ (hb x)) (ha x)
  inv_mem' := by
    intro a ha x
    have e : (Rt (ia a⁻¹)).mulVec x - x =
        -((Rt (ia a)).mulVec ((Rt (ia a⁻¹)).mulVec x) - (Rt (ia a⁻¹)).mulVec x) := by
      rw [mulVec_mulVec_inv_cancel]; abel
    rw [e]
    exact neg_mem (ha _)

theorem commutator_le_trivialOnQuotientSubgroup : commutator HH ≤ TrivialOnQuotientSubgroup ia Rt := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [commutatorElement_def]
  intro x
  set u := (Rt (ia (a⁻¹ * b⁻¹))).mulVec x with hudef
  have hu : (Rt (ia (b * a))).mulVec u = x := by
    rw [hudef, Matrix.mulVec_mulVec, ← map_mul, ← map_mul,
      show b * a * (a⁻¹ * b⁻¹) = 1 by group, map_one, map_one, Matrix.one_mulVec]
  have hx : (Rt (ia (a * b * a⁻¹ * b⁻¹))).mulVec x = (Rt (ia (a * b))).mulVec u := by
    rw [hudef, Matrix.mulVec_mulVec, ← map_mul, ← map_mul,
      show a * b * (a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹ by group]
  show (Rt (ia (a * b * a⁻¹ * b⁻¹))).mulVec x - x ∈ N0M Rt
  rw [hx]
  rw [show (Rt (ia (a * b))).mulVec u - x = (Rt (ia (a * b))).mulVec u - (Rt (ia (b * a))).mulVec u by
    rw [hu]]
  rw [← Matrix.sub_mulVec]
  exact Submodule.subset_span ⟨1, ia a, ia b, 1, u, by simp [map_mul]⟩

theorem mulVec_sub_mem_of_mem_closedCommutator [IsTopologicalRing W] (hN : IsClosed (N0M Rt : Set (Fin r → W)))
    (hc : ∀ i j, Continuous fun h => Rt (ia h) i j) :
    ∀ k ∈ ClosedCommutator HH, ∀ x, (Rt (ia k)).mulVec x - x ∈ N0M Rt := by
  have hcl : IsClosed (TrivialOnQuotientSubgroup ia Rt : Set HH) := by
    have : (TrivialOnQuotientSubgroup ia Rt : Set HH) =
        ⋂ x, (fun h => (Rt (ia h)).mulVec x - x) ⁻¹' (N0M Rt : Set (Fin r → W)) := by
      ext h
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
      rfl
    rw [this]
    exact isClosed_iInter fun x => hN.preimage
      (((continuous_matrix hc).matrix_mulVec continuous_const).sub continuous_const)
  intro k hk
  exact Subgroup.topologicalClosure_minimal _ (commutator_le_trivialOnQuotientSubgroup ia Rt) hcl hk

end

end Hzk
end G
end PadicSections

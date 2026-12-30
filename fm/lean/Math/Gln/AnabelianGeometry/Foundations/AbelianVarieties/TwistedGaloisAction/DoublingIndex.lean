import Mathlib

namespace PadicSections.G.DoublingCount

variable {M : Type} [AddCommGroup M]

def dbl (M : Type) [AddCommGroup M] : M →+ M := nsmulAddMonoidHom 2

theorem dbl_apply (t : M) : dbl M t = 2 • t := rfl

theorem cnt (Λ W : AddSubgroup M) (hΛW : Λ ≤ W) (hr : Λ.relIndex W ≠ 0) :
    W.relIndex (W.comap (dbl M)) ≤ Λ.relIndex (Λ.comap (dbl M)) ∧
    (Λ.relIndex (Λ.comap (dbl M)) ≠ 0 → W.relIndex (W.comap (dbl M)) ≠ 0) := by
  set D := Λ.comap (dbl M) with hD
  set S := W.comap (dbl M) with hS
  have hΛD : Λ ≤ D := fun t ht => by
    rw [hD, AddSubgroup.mem_comap, dbl_apply]; exact Λ.nsmul_mem ht 2
  have hDS : D ≤ S := fun t ht => by
    rw [hD, AddSubgroup.mem_comap] at ht
    rw [hS, AddSubgroup.mem_comap]; exact hΛW ht
  have hWS : W ≤ S := fun t ht => by
    rw [hS, AddSubgroup.mem_comap, dbl_apply]; exact W.nsmul_mem ht 2
  let μ : S →+ W :=
    { toFun := fun t => ⟨dbl M t, t.2⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hcomap : D.addSubgroupOf S = (Λ.addSubgroupOf W).comap μ := by
    ext t
    simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap]
    rfl
  have hDS_eq : D.relIndex S = (Λ.addSubgroupOf W).relIndex μ.range := by
    rw [AddSubgroup.relIndex, hcomap, AddSubgroup.index_comap]
  have hdvd : (Λ.addSubgroupOf W).relIndex μ.range ∣ Λ.relIndex W :=
    AddSubgroup.relIndex_dvd_index_of_normal _ _
  have hle : D.relIndex S ≤ Λ.relIndex W := by
    rw [hDS_eq]; exact Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hdvd
  have hne : D.relIndex S ≠ 0 := by
    rw [hDS_eq]; intro h0; rw [h0] at hdvd; exact hr (Nat.eq_zero_of_zero_dvd hdvd)
  have t1 := AddSubgroup.relIndex_mul_relIndex Λ D S hΛD hDS
  have t2 := AddSubgroup.relIndex_mul_relIndex Λ W S hΛW hWS
  refine ⟨?_, fun hd => ?_⟩
  · have : Λ.relIndex W * W.relIndex S ≤ Λ.relIndex W * Λ.relIndex D := by
      rw [t2, ← t1, mul_comm (Λ.relIndex W)]; exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero hr)
  · intro h0
    have : Λ.relIndex S = 0 := by rw [← t2, h0, mul_zero]
    rw [← t1] at this
    exact mul_ne_zero hd hne this

end PadicSections.G.DoublingCount

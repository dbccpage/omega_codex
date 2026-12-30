import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Index

noncomputable section
namespace FiniteCoverTheory.LemniscatePointCount
open Complex Matrix
open scoped ComplexConjugate
variable {G : Type} [Group G] (π : G →* unitaryGroup (Fin 2) ℂ) (H : Subgroup G)

def tr (z : G) : ℂ := (π z).1.trace

def half (j z : G) : ℂ := (tr π z - I * tr π (j * z)) / 2

structure Dihedral : Prop where
  index : H.index = 2
  det (z) : (π z).1.det = 1
  zero {z} : z ∉ H → tr π z = 0

variable {π H} {j g x y z : G}

theorem tr_one : tr π 1 = 2 := by simp [tr]

theorem tr_comm (x y) : tr π (x * y) = tr π (y * x) := by simp only [tr, map_mul]; exact trace_mul_comm ..

theorem tr_conj (g z) : tr π (g * z * g⁻¹) = tr π z := by rw [tr_comm, inv_mul_cancel_left]

theorem tr_inv (z) : tr π z⁻¹ = conj (tr π z) := by simp only [tr, map_inv]; exact trace_conjTranspose _

namespace Dihedral
variable (h : Dihedral π H)
include h

theorem add_inv (z) : (π z).1 + (π z⁻¹).1 = tr π z • 1 := by
  have e : (π z⁻¹).1 = (π z).1.adjugate := left_inv_eq_right_inv (a := (π z).1) (by simp) (by rw [mul_adjugate, h.det, one_smul])
  rw [e, adjugate_fin_two, tr, trace_fin_two]
  ext i k; fin_cases i <;> fin_cases k <;> simp [add_comm]

theorem tr_mul (x y) : tr π x * tr π y = tr π (x * y) + tr π (x⁻¹ * y) := by
  simpa [tr, add_mul] using congrArg (fun M => (M * (π y).1).trace) (h.add_inv x).symm

theorem conj_tr (z) : conj (tr π z) = tr π z := by
  have := h.tr_mul z 1
  rw [tr_one, mul_one, mul_one, tr_inv] at this; linear_combination -this

theorem mul_self (n : g ∉ H) : (π (g * g)).1 = -1 := eq_neg_of_add_eq_zero_left <| by
  simpa [h.zero n, add_mul] using congrArg (· * (π g).1) (h.add_inv g)

theorem inverts (n : g ∉ H) (m : z ∈ H) : π (g * z * g⁻¹) = π z⁻¹ := by
  have := Subtype.ext ((h.mul_self ((H.mul_mem_cancel_right m).not.2 n)).trans (h.mul_self n).symm)
  simp only [map_mul, map_inv, mul_assoc, mul_right_inj] at this ⊢
  exact eq_inv_of_mul_eq_one_right (by simpa only [mul_assoc] using mul_inv_eq_one.2 this)

theorem comm (a : x ∈ H) (b : y ∈ H) : π x * π y = π y * π x := by
  obtain ⟨g, n⟩ := SetLike.exists_not_mem_of_ne_top H fun e => by simpa [e] using h.index
  have := h.inverts n (mul_mem a b)
  rw [← conj_mul, map_mul, h.inverts n a, h.inverts n b] at this
  simpa using congrArg (·⁻¹) this.symm

theorem half_zero (m : j ∈ H) (n : z ∉ H) : half π j z = 0 := by simp [half, h.zero n, h.zero ((H.mul_mem_cancel_left m).not.2 n)]

theorem conj_half (z) : conj (half π j z) = (tr π z + I * tr π (j * z)) / 2 := by simp [half, h.conj_tr, map_ofNat]

variable (t : tr π j = 0)
include t

theorem tr_inv_mul (z) : tr π (j⁻¹ * z) = -tr π (j * z) := by linear_combination tr π z * t - h.tr_mul j z

theorem tr_twice (z) : tr π (j * (j * z)) = -tr π z := by
  have := h.tr_inv_mul t (j * z)
  rw [inv_mul_cancel_left] at this; linear_combination this

theorem half_inv (z) : half π j z⁻¹ = conj (half π j z) := by
  rw [h.conj_half, half, show j * z⁻¹ = (z * j⁻¹)⁻¹ by simp, tr_inv, tr_inv, h.conj_tr, h.conj_tr, tr_comm, h.tr_inv_mul t]; ring

variable (m : j ∈ H)
include m

theorem cosine (a : x ∈ H) (y) : 2 * tr π (x * y) = tr π x * tr π y - tr π (j * x) * tr π (j * y) := by
  have : tr π (j * x * (j * y)) = tr π (j * (j * (x * y))) := by simp only [tr, map_mul π, mul_assoc, Commute.left_comm (h.comm a m)]
  rw [h.tr_mul, h.tr_mul, this, h.tr_twice t, show (j * x)⁻¹ * (j * y) = x⁻¹ * y by group]; ring

theorem half_mul (a : x ∈ H) (y) : half π j (x * y) = half π j x * half π j y := by
  have := h.cosine t m (mul_mem m a) y
  rw [h.tr_twice t, mul_assoc] at this
  unfold half; linear_combination h.cosine t m a y / 4 - I / 4 * this - tr π (j * x) * tr π (j * y) / 4 * I_sq

theorem norm_half (a : z ∈ H) : ‖half π j z‖ ^ 2 = 1 := by
  have := h.half_mul t m a z⁻¹
  rw [h.half_inv t, mul_conj', mul_inv_cancel, show half π j 1 = 1 by simp [half, tr_one, t]] at this
  exact mod_cast this.symm

theorem half_outer (n : g ∉ H) (z) : half π j (g * z * g⁻¹) = conj (half π j z) := by
  have : tr π (j * (g * z * g⁻¹)) = tr π (j⁻¹ * z) := by
    rw [show j * (g * z * g⁻¹) = g * (g⁻¹ * j * g⁻¹⁻¹ * z) * g⁻¹ by group, tr_conj, tr, map_mul, h.inverts (inv_mem_iff.not.2 n) m, ← map_mul]; rfl
  rw [h.conj_half, half, tr_conj, this, h.tr_inv_mul t]; ring

end Dihedral
end FiniteCoverTheory.LemniscatePointCount

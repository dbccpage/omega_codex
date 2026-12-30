import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.ClosedSubring
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentUnitCriterion
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section E
variable {K : Type} [NormedCommRing K]
theorem oneUnit_one : U1 (1 : K) := by simp [U1]

theorem ringInverse_eq_of_mul_right_eq_one (u y : K) (h : u * y = 1) : Ring.inverse u = y := by
  have hU : IsUnit u := ⟨⟨u, y, h, by rw [mul_comm]; exact h⟩, rfl⟩
  calc Ring.inverse u = Ring.inverse u * (u * y) := by rw [h, mul_one]
    _ = (Ring.inverse u * u) * y := by ring
    _ = y := by rw [Ring.inverse_mul_cancel u hU, one_mul]
end E
section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormOneClass S] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
include C

def LaurentLogarithmicDerivative (x : K) : K := C.de x * Ring.inverse x

theorem isCompleteUltrametricRing_laurent : IsCompleteUltrametricRing K := ⟨C.um.1, C.um.2.1, C.um.2.2.1⟩

theorem norm_le_one_of_oneUnit (u : K) (hu : U1 u) : ‖u‖ ≤ 1 := by
  have := C.um.1
  have h : u = (u - 1) + 1 := by ring
  rw [h]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_of_lt hu) C.um.2.2.1)

theorem oneUnit_mul₂ (u v : K) (hu : U1 u) (hv : U1 v) : U1 (u * v) := by
  have := C.um.1
  unfold U1 at *
  have h : u * v - 1 = ((u - 1) * (v - 1) + (u - 1)) + (v - 1) := by ring
  rw [h]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hv)
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hu)
  refine lt_of_le_of_lt (norm_mul_le _ _) ?_
  calc ‖u - 1‖ * ‖v - 1‖ ≤ ‖u - 1‖ * 1 := by gcongr
    _ < 1 := by simpa using hu


theorem oneUnit_pow₂ (u : K) (hu : U1 u) (m : ℕ) : U1 (u ^ m) := by
  induction m with
  | zero => simpa using oneUnit_one (K := K)
  | succ m ih => rw [pow_succ]; exact oneUnit_mul₂ C _ _ ih hu

theorem exists_inv_of_oneUnit (u : K) (hu : U1 u) : ∃ y, u * y = 1 ∧ ‖y‖ ≤ 1 := by
  obtain ⟨y, hy, hn⟩ := exists_inv_one_add_norm_le_one (isCompleteUltrametricRing_laurent C) (u - 1) hu
  exact ⟨y, by simpa using hy, hn⟩

theorem isUnit_of_oneUnit₂ (u : K) (hu : U1 u) : IsUnit u := by
  obtain ⟨y, hy, -⟩ := exists_inv_of_oneUnit C u hu
  exact ⟨⟨u, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩


theorem norm_inverse_le_one_of_U1 (u : K) (hu : U1 u) : ‖Ring.inverse u‖ ≤ 1 := by
  obtain ⟨y, hy, hn⟩ := exists_inv_of_oneUnit C u hu
  rw [ringInverse_eq_of_mul_right_eq_one u y hy]; exact hn


theorem laurent_deriv_mul (hL1 : L1) (x y : K) : C.de (x * y) = x * C.de y + y * C.de x :=
  ((hL1 r S K C.toLr).2.1 x y).1

theorem laurent_deriv_one (hL1 : L1) : C.de (1 : K) = 0 := by
  have h := laurent_deriv_mul C hL1 1 1
  simp only [mul_one, one_mul] at h
  exact left_eq_add.mp h

theorem laurentLogarithmicDerivative_mul (hL1 : L1) (x y : K) (hx : IsUnit x) (hy : IsUnit y) :
    LaurentLogarithmicDerivative C (x * y) = LaurentLogarithmicDerivative C x + LaurentLogarithmicDerivative C y := by
  rcases hx with ⟨X, rfl⟩
  rcases hy with ⟨Y, rfl⟩
  unfold LaurentLogarithmicDerivative
  rw [laurent_deriv_mul C hL1, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
    mul_inv_rev, Units.val_mul]
  have h1 : (X : K) * ↑X⁻¹ = 1 := X.mul_inv
  have h2 : (Y : K) * ↑Y⁻¹ = 1 := Y.mul_inv
  calc ((X : K) * C.de ↑Y + ↑Y * C.de ↑X) * (↑Y⁻¹ * ↑X⁻¹)
      = C.de ↑Y * ↑Y⁻¹ * ((X : K) * ↑X⁻¹) + C.de ↑X * ↑X⁻¹ * ((Y : K) * ↑Y⁻¹) := by ring
    _ = C.de ↑X * ↑X⁻¹ + C.de ↑Y * ↑Y⁻¹ := by rw [h1, h2]; ring

theorem laurentLogarithmicDerivative_one (hL1 : L1) : LaurentLogarithmicDerivative C (1 : K) = 0 := by
  simp [LaurentLogarithmicDerivative, laurent_deriv_one C hL1]

theorem laurentLogarithmicDerivative_pow (hL1 : L1) (x : K) (hx : IsUnit x) (m : ℕ) :
    LaurentLogarithmicDerivative C (x ^ m) = (m : K) * LaurentLogarithmicDerivative C x := by
  induction m with
  | zero => simp [laurentLogarithmicDerivative_one C hL1]
  | succ m ih => rw [pow_succ, laurentLogarithmicDerivative_mul C hL1 _ _ (hx.pow m) hx, ih]; push_cast; ring


theorem norm_laurentLogarithmicDerivative_le_one (hL1 : L1) (u : K) (hu : U1 u) : ‖LaurentLogarithmicDerivative C u‖ ≤ 1 := by
  have h1 : ‖C.de u‖ ≤ ‖u‖ := ((hL1 r S K C.toLr).2.1 u u).2.2.1
  have h2 := norm_le_one_of_oneUnit C u hu
  have h3 := norm_inverse_le_one_of_U1 C u hu
  unfold LaurentLogarithmicDerivative
  calc ‖C.de u * Ring.inverse u‖ ≤ ‖C.de u‖ * ‖Ring.inverse u‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := by gcongr; exact h1.trans h2
    _ = 1 := one_mul 1

theorem laurentLogarithmicDerivative_eq_of_mul_eq (hN1 : N1) (hL1 : L1) (hL3 : L3) (x x' y y' : K) (hx : x ∈ C.A) (hx' : x' ∈ C.A)
    (hy : y ∈ C.B) (hy' : y' ∈ C.B) (ux : U1 x) (ux' : U1 x') (uy : U1 y) (h : x * y = x' * y') :
    LaurentLogarithmicDerivative C x = LaurentLogarithmicDerivative C x' := by
  obtain ⟨v', -, hv', hv'A, -⟩ := (hN1 K C.toCe).1 x' ux'
  obtain ⟨w, -, hw, -, hwB⟩ := (hN1 K C.toCe).1 y uy
  have ht1 : x * v' = y' * w := by
    calc x * v' = x * v' * (y * w) := by rw [hw, mul_one]
      _ = (x * y) * v' * w := by ring
      _ = (x' * y') * v' * w := by rw [h]
      _ = (x' * v') * y' * w := by ring
      _ = y' * w := by rw [hv', one_mul]
  have tA : x * v' ∈ C.A := mul_mem hx (hv'A hx')
  have tB : x * v' ∈ C.B := ht1 ▸ mul_mem hy' (hwB hy)
  obtain ⟨s, hs⟩ := (hL3 r O S K D C).2.2.1 _ tA tB
  have hxe : x = (x * v') * x' := by
    calc x = x * (x' * v') := by rw [hv', mul_one]
      _ = (x * v') * x' := by ring
  have uv' : IsUnit v' := ⟨⟨v', x', by rw [mul_comm]; exact hv', hv'⟩, rfl⟩
  have ut : IsUnit (x * v') := (isUnit_of_oneUnit₂ C x ux).mul uv'
  rw [hxe, laurentLogarithmicDerivative_mul C hL1 _ _ ut (isUnit_of_oneUnit₂ C x' ux'), hs]
  have h0 : LaurentLogarithmicDerivative C (C.c s) = 0 := by unfold LaurentLogarithmicDerivative; rw [laurent_deriv_const C s, zero_mul]
  rw [h0, zero_add]

theorem re_eq_zero_of_mem_B (x : K) (hx : x ∈ C.B) : C.re x = 0 := by
  have h0 := ((C.ft x).2.1).mp hx
  unfold Lr.re
  apply Finset.sum_eq_zero
  intro j _
  have := congrFun h0 (j, 0)
  simpa [po] using this

theorem norm_laurent_re_le (x : K) : ‖C.re x‖ ≤ ‖x‖ := by
  have hS := C.ul.1
  unfold Lr.re
  exact ultrametric_norm_finset_sum_le₂ hS Finset.univ _ ‖x‖ (norm_nonneg _)
    (fun j _ => (C.nr x ‖x‖ (norm_nonneg _)).mp le_rfl j (-1))

theorem laurent_re_sub (x y : K) : C.re (x - y) = C.re x - C.re y := by
  simp [Lr.re, Finset.sum_sub_distrib]

end D
end PadicSections.G.LocalCurveModels

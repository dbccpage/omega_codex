import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.CharacterUnitNsmul

open PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def chU (T : ThetaVarietyData K Ω) (u : T.Λ) (v : T.M) : Ωˣ := Additive.toMul (T.χ u v)

theorem characterUnit_nsmul_left (T : ThetaVarietyData K Ω) (m : ℕ) (u : T.Λ) (v : T.M) :
    chU T (m • u) v = chU T u v ^ m := by
  simp [chU, map_nsmul, toMul_nsmul]

theorem characterUnit_nsmul_right (T : ThetaVarietyData K Ω) (m : ℕ) (u : T.Λ) (v : T.M) :
    chU T u (m • v) = chU T u v ^ m := by
  simp [chU, map_nsmul, toMul_nsmul]

theorem characterUnit_neg_right (T : ThetaVarietyData K Ω) (u : T.Λ) (v : T.M) :
    chU T u (-v) = (chU T u v)⁻¹ := by
  simp [chU, map_neg, toMul_neg]

theorem characterUnit_neg_neg (T : ThetaVarietyData K Ω) (u : T.Λ) (v : T.M) :
    chU T (-u) (-v) = chU T u v := by
  simp [chU, map_neg, AddMonoidHom.neg_apply]

section
variable {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
include hT

theorem c_zero : T.c 0 = 1 := by
  have h2 := (hT.o2 0 0).2
  rw [add_zero, map_zero, AddMonoidHom.zero_apply, toMul_zero, mul_one] at h2
  exact mul_left_cancel (a := T.c 0) (h2.symm.trans (mul_one _).symm)

theorem th_ne : ∃ X, T.ϑ X ≠ 0 := by
  obtain ⟨L, hL, -⟩ := hT.o5h 0
  obtain ⟨X, hX⟩ := hT.o6c L hL
  exact ⟨X, (hT.o6d L hL X hX).1⟩

theorem c_neg (y : T.Λ) : T.c (-y) = T.c y := by
  obtain ⟨X, hX⟩ := th_ne hT
  obtain ⟨ε, hε⟩ := hT.o3
  have hε0 : ((ε : ℤ) : Ω) ≠ 0 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  have ha := hε (X + y)
  have hb := hT.o1 (-X) (-y)
  rw [hT.o1 X y] at ha
  have e1 : -X + ((-y : T.Λ) : T.M) = -(X + y) := by push_cast; abel
  rw [e1, ha, hε X] at hb
  have hv : T.χv (-y) (-X) = T.χv y X := by
    have := congrArg (fun u : Ωˣ => (u : Ω)) (characterUnit_neg_neg T y X)
    simpa [chU, ThetaVarietyData.χv] using this
  rw [hv] at hb
  have hχ : T.χv y X ≠ 0 := by simp [ThetaVarietyData.χv]
  apply Units.ext
  have : ((T.c y : Ω) - (T.c (-y) : Ω)) * (((ε : ℤ) : Ω) * T.χv y X * T.ϑ X) = 0 := by
    linear_combination hb
  rcases mul_eq_zero.mp this with h | h
  · exact (sub_eq_zero.mp h).symm
  · exfalso; simp_all

theorem c_sq (y : T.Λ) : T.c y ^ 2 = chU T y y := by
  have h2 := (hT.o2 y (-y)).2
  rw [add_neg_cancel, c_zero hT, c_neg hT] at h2
  have e : Additive.toMul (T.χ y ((-y : T.Λ) : T.M)) = (chU T y y)⁻¹ := by
    rw [← characterUnit_neg_right]; rfl
  rw [e] at h2
  rw [pow_two]
  exact (eq_of_mul_inv_eq_one h2.symm : _)

theorem c_nsmul (y : T.Λ) (a : ℕ) : T.c (a • y) = T.c y ^ (a ^ 2) := by
  induction a with
  | zero => simp [c_zero hT]
  | succ a ih =>
    have h2 := (hT.o2 (a • y) y).2
    rw [succ_nsmul, h2, ih]
    have e : Additive.toMul (T.χ (a • y) (y : T.M)) = (T.c y ^ 2) ^ a := by
      rw [c_sq hT]; exact characterUnit_nsmul_left T a y y
    rw [e, ← pow_mul, ← pow_succ, ← pow_add]
    congr 1; ring

end

end PadicSections.G.CharacterUnitNsmul

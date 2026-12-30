import Gln.AnabelianGeometry.TameKummerData.MetabelianMagnusModel

namespace TameKummerData
namespace G5Data

variable {R : Type} [CommRing R] (D : G5Data R)

theorem fin_two_vec_ext {m n : Fin 2 → R} (h0 : m 0 = n 0) (h1 : m 1 = n 1) : m = n := by
  funext i; fin_cases i
  · exact h0
  · exact h1

@[simp] theorem dx_apply_zero : (dx : Fin 2 → R) 0 = 1 := by simp [dx]
@[simp] theorem dx_apply_one : (dx : Fin 2 → R) 1 = 0 := by simp [dx]
@[simp] theorem dy_apply_zero : (dy : Fin 2 → R) 0 = 0 := by simp [dy]
@[simp] theorem dy_apply_one : (dy : Fin 2 → R) 1 = 1 := by simp [dy]

theorem T0_mul_inv_T0 : (D.T0 : R) * ((D.T0⁻¹ : Rˣ) : R) = 1 := Units.mul_inv D.T0
theorem T1_mul_inv_T1 : (D.T1 : R) * ((D.T1⁻¹ : Rˣ) : R) = 1 := Units.mul_inv D.T1

theorem e2_eq_inv_mul_inv_sub_one : D.e2 = ((D.T0⁻¹ : Rˣ) : R) * ((D.T1⁻¹ : Rˣ) : R) - 1 := by
  rw [e2, mul_inv, Units.val_mul]

theorem g5_key : D.e1 + ((D.T0⁻¹ : Rˣ) : R) * D.e0 = -((D.T1 : R) * D.e2) := by
  rw [e2_eq_inv_mul_inv_sub_one]; simp only [e0, e1]
  linear_combination D.T0_mul_inv_T0 + ((D.T0⁻¹ : Rˣ) : R) * D.T1_mul_inv_T1

theorem magnusPair_lin_apply_zero (b : D.Pr × D.Pr) (m : Fin 2 → R) :
    D.lin b m 0 = m 0 * (1 + D.e0 * b.1.2 0) + m 1 * (D.e1 * b.2.2 0) := by
  simp [lin]; ring

theorem magnusPair_lin_apply_one (b : D.Pr × D.Pr) (m : Fin 2 → R) :
    D.lin b m 1 = m 0 * (D.e0 * b.1.2 1) + m 1 * (1 + D.e1 * b.2.2 1) := by
  simp [lin]; ring

theorem xy_snd_apply_zero : D.xy.2 0 = 1 := by simp [xy, mul, x, y]
theorem xy_snd_apply_one : D.xy.2 1 = D.T0 := by simp [xy, mul, x, y]

theorem pa_map_add₂ (m n : Fin 2 → R) : D.pa (m + n) = D.pa m + D.pa n := by
  simp only [pa, Pi.add_apply]; ring
theorem pa_map_smul (r : R) (m : Fin 2 → R) : D.pa (r • m) = r * D.pa m := by
  simp only [pa, Pi.smul_apply, smul_eq_mul]; ring
theorem quotientCoordinate_add (m n : Fin 2 → R) : D.QuotientCoordinate₂ (m + n) = D.QuotientCoordinate₂ m + D.QuotientCoordinate₂ n := by
  simp only [QuotientCoordinate₂, Pi.add_apply]; ring
theorem quotientCoordinate_smul (r : R) (m : Fin 2 → R) : D.QuotientCoordinate₂ (r • m) = r * D.QuotientCoordinate₂ m := by
  simp only [QuotientCoordinate₂, Pi.smul_apply, smul_eq_mul]; ring

theorem magnusPair_mul_mem {g h : D.Pr} (hg : D.Mem g) (hh : D.Mem h) : D.Mem (D.mul g h) := by
  refine ⟨D.Aim.mul_mem hg.1 hh.1, ?_⟩
  simp only [mul, Units.val_mul, pa_map_add₂, pa_map_smul, hg.2, hh.2]; ring

theorem magnusPair_inv_mem {g : D.Pr} (hg : D.Mem g) : D.Mem (D.inv g) := by
  refine ⟨D.Aim.inv_mem hg.1, ?_⟩
  have hu : (g.1 : R) * ((g.1⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  simp only [inv]
  rw [← neg_smul, pa_map_smul, hg.2]
  linear_combination -hu

theorem magnusPair_mul_assoc (g h k : D.Pr) : D.mul (D.mul g h) k = D.mul g (D.mul h k) := by
  simp only [mul, Units.val_mul, mul_assoc, smul_add, mul_smul, add_assoc]

theorem magnusPair_one_mul (g : D.Pr) : D.mul D.one g = g := by simp [mul, one]
theorem magnusPair_mul_one (g : D.Pr) : D.mul g D.one = g := by simp [mul, one]
theorem magnusPair_inv_mul_cancel (g : D.Pr) : D.mul (D.inv g) g = D.one := by simp [mul, inv, one]

theorem magnusPair_commutator_mem_derived {g h : D.Pr} (hg : D.Mem g) (hh : D.Mem h) :
    D.Mem' (D.mul (D.mul g h) (D.mul (D.inv g) (D.inv h))) := by
  have hm := D.magnusPair_mul_mem (D.magnusPair_mul_mem hg hh) (D.magnusPair_mul_mem (D.magnusPair_inv_mem hg) (D.magnusPair_inv_mem hh))
  have h1 : (D.mul (D.mul g h) (D.mul (D.inv g) (D.inv h))).1 = 1 := by
    simp only [mul, inv]; rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, one_mul]
  refine ⟨h1, ?_⟩
  rw [hm.2, h1, Units.val_one, sub_self]

end G5Data
end TameKummerData

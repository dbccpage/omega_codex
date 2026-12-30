import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.CoefficientProducts
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem principalUnit_mul₄ {K : Type} [NormedCommRing K] (C : Ce K) {x y : K} (hx : U1 x) (hy : U1 y) : U1 (x * y) := by
  haveI := C.um.1
  unfold U1 at *
  have h1 : ‖x‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (x - 1) 1
    rw [sub_add_cancel] at this
    exact this.trans (max_le hx.le C.um.2.2.1)
  have h2 : ‖x * (y - 1)‖ < 1 := (norm_mul_le _ _).trans_lt (by nlinarith [norm_nonneg x, norm_nonneg (y - 1)])
  have h3 := IsUltrametricDist.norm_add_le_max (x * (y - 1)) (x - 1)
  have e : x * (y - 1) + (x - 1) = x * y - 1 := by ring
  rw [e] at h3
  exact h3.trans_lt (max_lt h2 hx)
theorem principalUnit_one {K : Type} [NormedCommRing K] : U1 (1 : K) := by unfold U1; simp
theorem principalUnit_zpow₂ {K : Type} [NormedCommRing K] (C : Ce K) (v : Kˣ) (h : U1 (v : K)) (h' : U1 ((v⁻¹ : Kˣ) : K)) (n : ℤ) : U1 ((v ^ n : Kˣ) : K) := by
  induction n using Int.induction_on with
  | zero => simpa using principalUnit_one
  | succ n ih => rw [zpow_add_one, Units.val_mul]; exact principalUnit_mul₄ C ih h
  | pred n ih => rw [zpow_sub_one, Units.val_mul]; exact principalUnit_mul₄ C ih h'
theorem coeff_inv_congr_on_disc {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) {x y : Kˣ}
    (h : L.co (x : K) j = L.co (y : K) j) : L.co ((x⁻¹ : Kˣ) : K) j = L.co ((y⁻¹ : Kˣ) : K) j := by
  have h1 := coeff_mul_congr_on_disc L j (coeff_mul_congr_on_disc L j (rfl : L.co ((x⁻¹ : Kˣ) : K) j = _) h) (rfl : L.co ((y⁻¹ : Kˣ) : K) j = _)
  have e1 : ((x⁻¹ : Kˣ) : K) * (x : K) * ((y⁻¹ : Kˣ) : K) = ((y⁻¹ : Kˣ) : K) := by rw [Units.inv_mul, one_mul]
  have e2 : ((x⁻¹ : Kˣ) : K) * (y : K) * ((y⁻¹ : Kˣ) : K) = ((x⁻¹ : Kˣ) : K) := by rw [mul_assoc, Units.mul_inv, mul_one]
  rw [e1, e2] at h1
  exact h1.symm
theorem coeff_zpow_congr_on_disc {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) {x y : Kˣ}
    (h : L.co (x : K) j = L.co (y : K) j) (n : ℤ) : L.co ((x ^ n : Kˣ) : K) j = L.co ((y ^ n : Kˣ) : K) j := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul]; exact coeff_mul_congr_on_disc L j ih h
  | pred n ih => rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul]; exact coeff_mul_congr_on_disc L j ih (coeff_inv_congr_on_disc L j h)
theorem coeff_prod_congr_on_disc {r : ℕ} {S K ι : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (T : Finset ι) (x y : ι → K)
    (h : ∀ i ∈ T, L.co (x i) j = L.co (y i) j) : L.co (∏ i ∈ T, x i) j = L.co (∏ i ∈ T, y i) j := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_congr_on_disc L j (h a (Finset.mem_insert_self a T)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem class_prod_zpow {K ι : Type} [NormedCommRing K] (C : Ce K) (T : Finset ι) (v : ι → Kˣ) (n : ι → ℤ) :
    C.cl ((∏ i ∈ T, v i ^ n i : Kˣ) : K) = ∑ i ∈ T, n i • C.cl (v i : K) := by
  rw [class_unit_eq_mk]
  simp only [class_unit_eq_mk]
  rw [ofMul_prod]
  simp only [ofMul_zpow]
  rw [← QuotientAddGroup.mk'_apply, map_sum]
  simp only [map_zsmul, QuotientAddGroup.mk'_apply]
end PadicSections.G.LocalCurveModels.Q

import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint

namespace PadicSections.G.QuaternionBilinearForm

variable {R : Type} [Ring R] [NoZeroDivisors R] [CharZero R] {d : R → ℤ}

theorem eq_zero_of_zsmul_eq_zero_of_ne_zero {n : ℤ} {w : R} (hn : n ≠ 0) (h : n • w = 0) : w = 0 := by
  rw [zsmul_eq_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (Int.cast_ne_zero.mpr hn)
  · exact h

section
variable (hP : ∀ x y : R, d (x + y) + d (x - y) = 2 * d x + 2 * d y)
include hP

theorem d_zero : d 0 = 0 := by
  have := hP 0 0; simp at this; linarith

theorem d_neg (y : R) : d (-y) = d y := by
  have := hP 0 y; rw [zero_add, zero_sub, d_zero hP] at this; linarith

theorem d_three (x y z : R) : d (x + y + z) + d x + d y + d z = d (x + y) + d (x + z) + d (y + z) := by
  have h1 := hP (x + z) y
  have h2 := hP (y + z) x
  have h3 := hP (x - y) z
  have h4 := hP x y
  have e1 : x + z + y = x + y + z := by abel
  have e2 : y + z + x = x + y + z := by abel
  have e3 : x - y - z = -(y + z - x) := by abel
  have e4 : x - y + z = x + z - y := by abel
  rw [e1] at h1; rw [e2] at h2; rw [e3, d_neg hP, e4] at h3
  linarith

def b (d : R → ℤ) (x y : R) : ℤ := d (x + y) - d x - d y

theorem b_comm (x y : R) : b d x y = b d y x := by unfold b; rw [add_comm]; ring

theorem b_add_left (x y z : R) : b d (x + y) z = b d x z + b d y z := by
  unfold b; have := d_three hP x y z; linarith

def bh (y : R) : R →+ ℤ := AddMonoidHom.mk' (fun x => b d x y) (fun x x' => b_add_left hP x x' y)

theorem b_zsmul_left (n : ℤ) (x y : R) : b d (n • x) y = n * b d x y := by
  have := map_zsmul (bh hP y) n x; simpa [bh] using this

theorem b_zsmul_right (n : ℤ) (x y : R) : b d x (n • y) = n * b d x y := by
  rw [b_comm hP, b_zsmul_left hP, b_comm hP]

theorem b_add_right (x y z : R) : b d x (y + z) = b d x y + b d x z := by
  rw [b_comm hP, b_add_left hP, b_comm hP x, b_comm hP x]

theorem b_neg_left (x y : R) : b d (-x) y = - b d x y := by
  have := map_neg (bh hP y) x; simpa [bh] using this

theorem b_neg_right (x y : R) : b d x (-y) = - b d x y := by
  rw [b_comm hP, b_neg_left hP, b_comm hP]

theorem b_sub_left (x y z : R) : b d (x - y) z = b d x z - b d y z := by
  rw [sub_eq_add_neg, b_add_left hP, b_neg_left hP]; ring

theorem b_sub_right (x y z : R) : b d x (y - z) = b d x y - b d x z := by
  rw [sub_eq_add_neg, b_add_right hP, b_neg_right hP]; ring

theorem b_self (x : R) : b d x x = 2 * d x := by
  have := hP x x; rw [sub_self, d_zero hP] at this; unfold b; linarith

theorem b_zero_left (y : R) : b d 0 y = 0 := by
  have := b_add_left hP 0 0 y; simp at this; linarith

theorem polarForm_intCast_mul_right (n : ℤ) (x y : R) : b d x ((n : R) * y) = n * b d x y := by
  rw [← zsmul_eq_mul, b_zsmul_right hP]

theorem polarForm_intCast_mul_left (n : ℤ) (x y : R) : b d ((n : R) * x) y = n * b d x y := by
  rw [← zsmul_eq_mul, b_zsmul_left hP]

end
end PadicSections.G.QuaternionBilinearForm

namespace PadicSections.G.QuaternionBilinearForm
variable {R : Type} [Ring R] [NoZeroDivisors R] [CharZero R] {d : R → ℤ}
section
variable (hP : ∀ x y : R, d (x + y) + d (x - y) = 2 * d x + 2 * d y)
  (hM : ∀ x y : R, d (x * y) = d x * d y) (hd : ∀ x : R, d x = 0 → x = 0)
include hP hM

theorem polar_mul_left_mul_left (x y z : R) : b d (x * y) (x * z) = d x * b d y z := by
  unfold b; rw [← mul_add, hM, hM, hM]; ring

theorem polar_mul_right_mul_right (x y z : R) : b d (y * x) (z * x) = d x * b d y z := by
  unfold b; rw [← add_mul, hM, hM, hM]; ring

theorem polar_mul_add_polar_mul_eq_mul (x w y z : R) : b d (x * y) (w * z) + b d (w * y) (x * z) = b d x w * b d y z := by
  have h := polar_mul_left_mul_left hP hM (x + w) y z
  rw [add_mul, add_mul, b_add_left hP, b_add_right hP, b_add_right hP,
    polar_mul_left_mul_left hP hM x, polar_mul_left_mul_left hP hM w] at h
  have e : d (x + w) = b d x w + d x + d w := by unfold b; ring
  rw [e] at h; linear_combination h

theorem b_conj (x y z : R) : b d (x * y) z + b d y (x * z) = b d x 1 * b d y z := by
  have h := polar_mul_add_polar_mul_eq_mul hP hM x 1 y z
  simpa using h

theorem t_one (h1 : d 1 = 1) : b d (1 : R) 1 = 2 := by rw [b_self hP, h1]; norm_num

omit hM in
theorem nondeg (hd : ∀ x : R, d x = 0 → x = 0) (u : R) (h : ∀ z, b d u z = 0) : u = 0 := by
  apply hd; have := h u; rw [b_self hP] at this; linarith

include hd in
theorem quad (x : R) : x * x - ((b d x 1 : ℤ) : R) * x + ((d x : ℤ) : R) = 0 := by
  apply nondeg hP hd
  intro z
  have e1 := b_conj hP hM x x z
  have e2 := polar_mul_left_mul_left hP hM x 1 z
  rw [mul_one] at e2
  have e3 : ((d x : ℤ) : R) = ((d x : ℤ) : R) * 1 := (mul_one _).symm
  rw [e3, b_add_left hP, b_sub_left hP, polarForm_intCast_mul_left hP, polarForm_intCast_mul_left hP]
  rw [e2] at e1
  linear_combination e1

include hd in
theorem pure_sq (x : R) (ht : b d x 1 = 0) : x * x = -((d x : ℤ) : R) := by
  have := quad hP hM hd x; rw [ht, Int.cast_zero, zero_mul, sub_zero] at this; exact eq_neg_of_add_eq_zero_left this

include hd in
theorem pure_anti (x y : R) (hx : b d x 1 = 0) (hy : b d y 1 = 0) :
    x * y + y * x = -((b d x y : ℤ) : R) := by
  have hxy : b d (x + y) 1 = 0 := by rw [b_add_left hP, hx, hy]; ring
  have h := pure_sq hP hM hd (x + y) hxy
  have h2 := pure_sq hP hM hd x hx
  have h3 := pure_sq hP hM hd y hy
  have e : d (x + y) = b d x y + d x + d y := by unfold b; ring
  rw [e] at h; push_cast at h ⊢
  rw [add_mul, mul_add, mul_add, h2, h3] at h
  rw [← sub_eq_zero] at h ⊢; rw [← h]; abel

end
end PadicSections.G.QuaternionBilinearForm

namespace PadicSections.G.QuaternionBilinearForm
variable {R : Type} [Ring R] [NoZeroDivisors R] [CharZero R] {d : R → ℤ}

theorem main (hP : ∀ x y : R, d (x + y) + d (x - y) = 2 * d x + 2 * d y)
    (hM : ∀ x y : R, d (x * y) = d x * d y) (hd : ∀ x : R, d x = 0 → x = 0) (h1 : d 1 = 1)
    (x0 y0 : R) (hxy : x0 * y0 ≠ y0 * x0) :
    ∃ (I J : R) (m n : ℤ), I * J = -(J * I) ∧ m ≠ 0 ∧ n ≠ 0 ∧ I * I = m ∧ J * J = n ∧
      ∀ z : R, ∃ (N : ℤ) (c : Fin 4 → ℤ), N ≠ 0 ∧ N • z = c 0 • 1 + c 1 • I + c 2 • J + c 3 • (I * J) := by
  have t1 : b d (1 : R) 1 = 2 := t_one hP hM h1
  have dne : ∀ u : R, u ≠ 0 → d u ≠ 0 := fun u hu h => hu (hd u h)
  set I : R := (2 : ℤ) • x0 - b d x0 1 • (1 : R) with hI
  set Y : R := (2 : ℤ) • y0 - b d y0 1 • (1 : R) with hY
  have tI : b d I 1 = 0 := by
    rw [hI, b_sub_left hP, b_zsmul_left hP, b_zsmul_left hP, t1]; ring
  have tY : b d Y 1 = 0 := by
    rw [hY, b_sub_left hP, b_zsmul_left hP, b_zsmul_left hP, t1]; ring
  have cIY : I * Y - Y * I = (4 : ℤ) • (x0 * y0 - y0 * x0) := by
    simp only [hI, hY, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
    module
  have cne : x0 * y0 - y0 * x0 ≠ 0 := sub_ne_zero.mpr hxy
  have cIY0 : I * Y - Y * I ≠ 0 := by
    rw [cIY]; intro h; exact cne (eq_zero_of_zsmul_eq_zero_of_ne_zero (by norm_num) h)
  have I0 : I ≠ 0 := by intro h; apply cIY0; rw [h]; simp
  have dI : d I ≠ 0 := dne I I0
  have gI : b d I I ≠ 0 := by rw [b_self hP]; exact mul_ne_zero (by norm_num) dI
  set J : R := b d I I • Y - b d Y I • I with hJ
  have tJ : b d J 1 = 0 := by
    rw [hJ, b_sub_left hP, b_zsmul_left hP, b_zsmul_left hP, tI, tY]; ring
  have bJI : b d J I = 0 := by
    rw [hJ, b_sub_left hP, b_zsmul_left hP, b_zsmul_left hP, b_comm hP Y I]; ring
  have bIJ : b d I J = 0 := by rw [b_comm hP]; exact bJI
  have aIJ : I * J = -(J * I) := by
    have := pure_anti hP hM hd I J tI tJ
    rw [bIJ, Int.cast_zero, neg_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have cIJ : I * J - J * I = b d I I • (I * Y - Y * I) := by
    simp only [hJ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    module
  have J0 : J ≠ 0 := by
    intro h
    have h' : b d I I • (I * Y - Y * I) = 0 := by rw [← cIJ, h]; simp
    exact cIY0 (eq_zero_of_zsmul_eq_zero_of_ne_zero gI h')
  have dJ : d J ≠ 0 := dne J J0
  have gJ : b d J J ≠ 0 := by rw [b_self hP]; exact mul_ne_zero (by norm_num) dJ
  set K : R := I * J with hK
  have K0 : K ≠ 0 := mul_ne_zero I0 J0
  have gK : b d K K ≠ 0 := by rw [b_self hP]; exact mul_ne_zero (by norm_num) (dne K K0)
  have sqI : I * I = ((-d I : ℤ) : R) * 1 := by
    rw [mul_one, Int.cast_neg]; exact pure_sq hP hM hd I tI
  have sqJ : J * J = ((-d J : ℤ) : R) := by
    rw [Int.cast_neg]; exact pure_sq hP hM hd J tJ
  have tK : b d K 1 = 0 := by
    have := b_conj hP hM I J 1
    rw [mul_one, bJI, tI] at this; rw [hK]; linarith
  have bKI : b d K I = 0 := by
    have := b_conj hP hM I J I
    rw [sqI, polarForm_intCast_mul_right hP, tJ, tI] at this; rw [hK]; linarith
  have bKJ : b d K J = 0 := by
    have := polar_mul_right_mul_right hP hM J I 1
    rw [one_mul, tI] at this; rw [hK]; linarith
  refine ⟨I, J, -d I, -d J, aIJ, neg_ne_zero.mpr dI, neg_ne_zero.mpr dJ, by rw [sqI, mul_one], sqJ, ?_⟩
  intro z
  have b1I : b d 1 I = 0 := by rw [b_comm hP]; exact tI
  have b1J : b d 1 J = 0 := by rw [b_comm hP]; exact tJ
  have b1K : b d 1 K = 0 := by rw [b_comm hP]; exact tK
  have bIK : b d I K = 0 := by rw [b_comm hP]; exact bKI
  have bJK : b d J K = 0 := by rw [b_comm hP]; exact bKJ
  have g0 : b d (1 : R) 1 ≠ 0 := by rw [t1]; norm_num
  refine ⟨b d 1 1 * b d I I * b d J J * b d K K,
    ![b d I I * b d J J * b d K K * b d z 1, b d 1 1 * b d J J * b d K K * b d z I,
      b d 1 1 * b d I I * b d K K * b d z J, b d 1 1 * b d I I * b d J J * b d z K],
    mul_ne_zero (mul_ne_zero (mul_ne_zero g0 gI) gJ) gK, ?_⟩
  set k : R := (b d 1 1 * b d I I * b d J J * b d K K) • z -
    ((b d I I * b d J J * b d K K * b d z 1) • (1 : R) + (b d 1 1 * b d J J * b d K K * b d z I) • I +
      (b d 1 1 * b d I I * b d K K * b d z J) • J + (b d 1 1 * b d I I * b d J J * b d z K) • K) with hk
  have bk1 : b d k 1 = 0 := by
    rw [hk]; simp only [b_sub_left hP, b_add_left hP, b_zsmul_left hP, tI, tJ, tK]; ring
  have bkI : b d k I = 0 := by
    rw [hk]; simp only [b_sub_left hP, b_add_left hP, b_zsmul_left hP, b1I, bJI, bKI]; ring
  have bkJ : b d k J = 0 := by
    rw [hk]; simp only [b_sub_left hP, b_add_left hP, b_zsmul_left hP, b1J, bIJ, bKJ]; ring
  have bkK : b d k K = 0 := by
    rw [hk]; simp only [b_sub_left hP, b_add_left hP, b_zsmul_left hP, b1K, bIK, bJK]; ring
  have eI : k * I = -(I * k) := by
    have := pure_anti hP hM hd k I bk1 tI
    rw [bkI, Int.cast_zero, neg_zero] at this; exact eq_neg_of_add_eq_zero_left this
  have eJ : k * J = -(J * k) := by
    have := pure_anti hP hM hd k J bk1 tJ
    rw [bkJ, Int.cast_zero, neg_zero] at this; exact eq_neg_of_add_eq_zero_left this
  have eK : k * K + K * k = 0 := by
    have := pure_anti hP hM hd k K bk1 tK
    rw [bkK, Int.cast_zero, neg_zero] at this; exact this
  have cK : k * K = K * k := by
    rw [hK, ← mul_assoc, eI, neg_mul, mul_assoc, eJ, mul_neg, neg_neg, ← mul_assoc]
  have kK : k * K = 0 := by
    rw [← cK] at eK
    have h2 : (2 : ℤ) • (k * K) = 0 := by rw [two_zsmul]; exact eK
    exact eq_zero_of_zsmul_eq_zero_of_ne_zero (by norm_num) h2
  have k0 : k = 0 := (mul_eq_zero.mp kK).resolve_right K0
  exact sub_eq_zero.mp k0
end PadicSections.G.QuaternionBilinearForm

namespace PadicSections.G.LocalCurveModels

theorem qa_holds : PadicSections.G.LocalCurveModels.H.QuadraticDegreeAlgebra := by
  intro R _ _ _ d h1 hall hnc
  obtain ⟨x0, y0, hxy⟩ := hnc
  exact PadicSections.G.QuaternionBilinearForm.main (fun x y => (hall x y).2.1) (fun x y => (hall x y).1)
    (fun x => (hall x x).2.2) h1 x0 y0 hxy

end PadicSections.G.LocalCurveModels

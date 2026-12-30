import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.Uniqueness
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6C
variable {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr r S K)

theorem coeff_disc_mul_congr (j : Fin (r + 1)) {x x' y y' : K} (hx : L.co x j = L.co x' j) (hy : L.co y j = L.co y' j) :
    L.co (x * y) j = L.co (x' * y') j := by
  funext n
  have h1 := L.mu x y j n
  have h2 := L.mu x' y' j n
  rw [hx, hy] at h1
  exact h1.unique h2

theorem coeff_disc_pow_congr (j : Fin (r + 1)) {x y : K} (h : L.co x j = L.co y j) (n : ℕ) : L.co (x ^ n) j = L.co (y ^ n) j := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih => rw [pow_succ, pow_succ]; exact coeff_disc_mul_congr L j ih h

theorem coeff_parameter_mul_shift (j : Fin (r + 1)) {x : K} (hx : L.co x j = Pi.single 1 1) (z : K) (m : ℤ) :
    L.co (x * z) j m = L.co z j (m - 1) := by
  rw [co_mul_fin L z j {1} (fun i hi => by rw [hx]; exact Pi.single_eq_of_ne (Finset.notMem_singleton.1 hi) _) m]
  simp [hx]

theorem coeff_parameterInv_mul_shift (j : Fin (r + 1)) {x : K} (hx : L.co x j = Pi.single (-1) 1) (z : K) (m : ℤ) :
    L.co (x * z) j m = L.co z j (m + 1) := by
  rw [co_mul_fin L z j {-1} (fun i hi => by rw [hx]; exact Pi.single_eq_of_ne (Finset.notMem_singleton.1 hi) _) m]
  simp [hx]

theorem coeff_inv_eq_single_neg_one (j : Fin (r + 1)) {x x' : K} (hx : L.co x j = Pi.single 1 1) (h : x * x' = 1) :
    L.co x' j = Pi.single (-1) 1 := by
  funext n
  have := coeff_parameter_mul_shift L j hx x' (n + 1)
  rw [h, laurentCoeff_one₂, add_sub_cancel_right] at this
  rw [← this]
  by_cases hn : n = -1
  · subst hn; simp
  · rw [if_neg (by omega), Pi.single_eq_of_ne hn]

theorem coeff_pow_eq_single (j : Fin (r + 1)) {x : K} (hx : L.co x j = Pi.single 1 1) (n : ℕ) :
    L.co (x ^ n) j = Pi.single (n : ℤ) 1 := by
  induction n with
  | zero =>
    funext m; rw [pow_zero, laurentCoeff_one₂]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm]; push_cast; rw [Pi.single_eq_of_ne hm]
  | succ n ih =>
    funext m
    rw [pow_succ, mul_comm, coeff_parameter_mul_shift L j hx, ih]
    by_cases hm : m = n + 1
    · subst hm; push_cast; simp
    · push_cast
      rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne hm]

theorem coeff_parameterInv_pow_mul_shift (j : Fin (r + 1)) {x' : K} (hx : L.co x' j = Pi.single (-1) 1) (z : K) (N : ℕ) (m : ℤ) :
    L.co (x' ^ N * z) j m = L.co z j (m + N) := by
  induction N generalizing m with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_assoc, coeff_parameterInv_mul_shift L j hx, ih]
    congr 1; push_cast; ring

end O6C
end PadicSections.G.LocalCurveModels

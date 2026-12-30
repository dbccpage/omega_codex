import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.Main
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section LtL_R1_Asec
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

def LaurentDerivationAddHom (hd : ∀ x y : K, L.de (x * y) = x * L.de y + y * L.de x ∧ L.de (x + y) = L.de x + L.de y ∧ ‖L.de x‖ ≤ ‖x‖) : K →+ K where
  toFun := L.de
  map_zero' := by
    have h := (hd 0 0).2.1
    rw [add_zero] at h
    have h2 : L.de 0 + L.de 0 = L.de 0 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  map_add' x y := (hd x y).2.1

variable (hd : ∀ x y : K, L.de (x * y) = x * L.de y + y * L.de x ∧ L.de (x + y) = L.de x + L.de y ∧ ‖L.de x‖ ≤ ‖x‖)
include hd

theorem laurentDerivation_one : L.de 1 = 0 := by
  have h := (hd 1 1).1
  rw [mul_one, one_mul] at h
  have h2 : L.de 1 + L.de 1 = L.de 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem laurentDerivation_natCast (n : ℕ) : L.de (n : K) = 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact (LaurentDerivationAddHom L hd).map_zero
  | succ n ih => rw [Nat.cast_succ, (hd _ _).2.1, ih, laurentDerivation_one L hd, add_zero]

theorem laurentDerivation_eq_zero_of_mul_eq_one (c m : K) (hm : L.de m = 0) (hcm : c * m = 1) : L.de c = 0 := by
  have h := (hd c m).1
  rw [hcm, laurentDerivation_one L hd, hm, mul_zero, zero_add] at h
  calc L.de c = (c * m) * L.de c := by rw [hcm, one_mul]
    _ = c * (m * L.de c) := by ring
    _ = 0 := by rw [← h, mul_zero]

theorem mul_laurentDerivation_pow (u : K) (N : ℕ) : u * L.de (u ^ N) = (N : K) * u ^ N * L.de u := by
  induction N with
  | zero => simp [laurentDerivation_one L hd]
  | succ N ih =>
    rw [pow_succ, (hd _ _).1]
    calc u * (u ^ N * L.de u + u * L.de (u ^ N)) = u ^ N * u * L.de u + u * (u * L.de (u ^ N)) := by ring
      _ = _ := by rw [ih]; push_cast; ring
end LtL_R1_Asec
end PadicSections.G.LocalCurveModels

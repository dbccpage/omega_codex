import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.Main
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section LtL_R1_Csec
variable {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr r S K)

theorem norm_laurentCoeff_le₃ (x : K) (j : Fin (r + 1)) (i : ℤ) : ‖L.co x j i‖ ≤ ‖x‖ :=
  (L.nr x ‖x‖ (norm_nonneg _)).1 le_rfl j i

def LaurentCoeffAddHom₄ (j : Fin (r + 1)) (i : ℤ) : K →+ S where
  toFun x := L.co x j i
  map_zero' := by simp
  map_add' x y := by simp

theorem continuous_coeffEval (j : Fin (r + 1)) (i : ℤ) : Continuous (LaurentCoeffAddHom₄ L j i) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun x => by
    show ‖L.co x j i‖ ≤ 1 * ‖x‖; rw [one_mul]; exact norm_laurentCoeff_le₃ L x j i)

theorem laurentCoeff_const_mul (s : S) (x : K) (j : Fin (r + 1)) (n : ℤ) : L.co (L.c s * x) j n = s * L.co x j n := by
  have h := L.mu (L.c s) x j n
  have h2 : HasSum (fun i => L.co (L.c s) j i * L.co x j (n - i)) (s * L.co x j n) := by
    have h3 := hasSum_single (f := fun i => L.co (L.c s) j i * L.co x j (n - i)) 0 (fun i hi => by rw [L.cs]; simp [hi])
    simpa [L.cs] using h3
  exact h.unique h2

theorem laurentCoeff_one₃ (j : Fin (r + 1)) (n : ℤ) : L.co 1 j n = if n = 0 then 1 else 0 := by
  rw [← map_one L.c, L.cs]

theorem ringInverse_natCast_succ_eq_const₂ (k : ℕ) (hk : IsUnit ((k + 1 : ℕ) : K)) :
    Ring.inverse ((k + 1 : ℕ) : K) = L.c (Ring.inverse ((k + 1 : ℕ) : S)) := by
  have hS : ((k + 1 : ℕ) : S) ≠ 0 := by
    intro h0
    have hK : ((k + 1 : ℕ) : K) = 0 := by rw [← map_natCast L.c, h0, map_zero]
    rw [hK, isUnit_zero_iff] at hk
    have h1 := laurentCoeff_one₃ L 0 0
    rw [← hk] at h1
    simp at h1
  have hc : ((k + 1 : ℕ) : K) * L.c (Ring.inverse ((k + 1 : ℕ) : S)) = 1 := by
    rw [← map_natCast L.c, ← map_mul, Ring.inverse_eq_inv, mul_inv_cancel₀ hS, map_one]
  calc Ring.inverse ((k + 1 : ℕ) : K) = Ring.inverse ((k + 1 : ℕ) : K) * (((k + 1 : ℕ) : K) * L.c (Ring.inverse ((k + 1 : ℕ) : S))) := by rw [hc, mul_one]
    _ = (Ring.inverse ((k + 1 : ℕ) : K) * ((k + 1 : ℕ) : K)) * L.c (Ring.inverse ((k + 1 : ℕ) : S)) := by ring
    _ = _ := by rw [Ring.inverse_mul_cancel _ hk, one_mul]
end LtL_R1_Csec
end PadicSections.G.LocalCurveModels

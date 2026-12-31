import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

namespace PadicSections.G.SecondDifference

open PadicSections.G.ThetaVarieties

variable {M Ω : Type} [AddCommGroup M] [Field Ω]

def bt (Q : M → Ωˣ) (U V : M) : Ωˣ := Q (U + V) * Q 0 * (Q U)⁻¹ * (Q V)⁻¹

theorem hD {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (x a b : M) :
    ((Q (x + a + b) : Ωˣ) : Ω) * Q x * Q a * Q b = (Q (a + b) : Ω) * Q 0 * Q (x + a) * Q (x + b) := by
  have h := congrArg (fun u : Ωˣ => (u : Ω)) (hQ 0 a b x)
  simp only [zero_add, Units.val_mul] at h
  have e1 : a + b + x = x + a + b := by abel
  have e2 : a + x = x + a := by abel
  have e3 : b + x = x + b := by abel
  rw [e1, e2, e3] at h
  linear_combination h

theorem secondDifference_mul_eq (Q : M → Ωˣ) (U V : M) :
    ((bt Q U V : Ωˣ) : Ω) * Q U * Q V = Q (U + V) * Q 0 := by
  simp only [bt, Units.val_mul]
  have h1 : ((Q U : Ωˣ) : Ω) * ((Q U)⁻¹ : Ωˣ) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : ((Q V : Ωˣ) : Ω) * ((Q V)⁻¹ : Ωˣ) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  linear_combination ((Q (U + V) : Ω) * Q 0) * (((Q V)⁻¹ : Ωˣ) : Ω) * (Q V : Ω) * h1 + ((Q (U + V) : Ω) * Q 0) * h2

theorem secondDifference_add_left {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (a a' b : M) : bt Q (a + a') b = bt Q a b * bt Q a' b := by
  apply Units.ext
  have h := hD hQ a a' b
  have v1 := secondDifference_mul_eq Q (a + a') b
  have v2 := secondDifference_mul_eq Q a b
  have v3 := secondDifference_mul_eq Q a' b
  have n1 := (Q (a + a')).ne_zero
  have n2 := (Q a).ne_zero
  have n3 := (Q a').ne_zero
  have n4 := (Q b).ne_zero
  have n5 := (Q 0).ne_zero
  rw [Units.val_mul]
  have : ((bt Q (a + a') b : Ωˣ) : Ω) * (Q (a + a') * Q b * (Q a * Q b) * (Q a' * Q b)) =
      ((bt Q a b : Ωˣ) : Ω) * (bt Q a' b : Ωˣ) * (Q (a + a') * Q b * (Q a * Q b) * (Q a' * Q b)) := by
    linear_combination (↑(Q a) * ↑(Q b) * (↑(Q a') * ↑(Q b))) * v1
      - (↑(bt Q a' b) * ↑(Q a') * ↑(Q b) * ↑(Q (a + a')) * ↑(Q b)) * v2
      - (↑(Q (a + b)) * ↑(Q 0) * ↑(Q (a + a')) * ↑(Q b)) * v3
      + ((Q 0 : Ω) * Q b) * h
  exact mul_right_cancel₀ (by simp [n1, n2, n3, n4]) this

theorem secondDifference_comm (Q : M → Ωˣ) (a b : M) : bt Q a b = bt Q b a := by
  simp only [bt, add_comm a b]; exact mul_right_comm _ _ _

def secondDifferenceLeftHom {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (b : M) : M →+ Additive Ωˣ :=
  AddMonoidHom.mk' (fun X => Additive.ofMul (bt Q X b)) fun X Y => by
    simp only [secondDifference_add_left hQ]; rfl

theorem secondDifference_nsmul_left {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (n : ℕ) (X b : M) : bt Q (n • X) b = bt Q X b ^ n := by
  have := congrArg Additive.toMul ((secondDifferenceLeftHom hQ b).map_nsmul n X)
  simpa [secondDifferenceLeftHom] using this

theorem secondDifference_neg_left {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (X b : M) : bt Q (-X) b = (bt Q X b)⁻¹ := by
  have := congrArg Additive.toMul ((secondDifferenceLeftHom hQ b).map_neg X)
  simpa [secondDifferenceLeftHom] using this

end PadicSections.G.SecondDifference

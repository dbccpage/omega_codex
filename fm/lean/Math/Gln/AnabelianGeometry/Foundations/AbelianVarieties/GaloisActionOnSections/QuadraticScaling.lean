import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.SecondDifference

namespace PadicSections.G.QuadraticScaling

open PadicSections.G.ThetaVarieties PadicSections.G.SecondDifference

variable {M Ω : Type} [AddCommGroup M] [Field Ω]

theorem secondDifference_neg_right {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (X b : M) : bt Q X (-b) = (bt Q X b)⁻¹ := by
  rw [secondDifference_comm, secondDifference_neg_left hQ, secondDifference_comm]

theorem secondDifference_nsmul_right {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (n : ℕ) (X b : M) : bt Q X (n • b) = bt Q X b ^ n := by
  rw [secondDifference_comm, secondDifference_nsmul_left hQ, secondDifference_comm]

theorem secondDifference_add_right {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (X a b : M) : bt Q X (a + b) = bt Q X a * bt Q X b := by
  rw [secondDifference_comm, secondDifference_add_left hQ, secondDifference_comm Q a, secondDifference_comm Q b]

theorem secondDifference_neg_neg {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (X Y : M) : bt Q (-X) (-Y) = bt Q X Y := by
  rw [secondDifference_neg_left hQ, secondDifference_neg_right hQ, inv_inv]

theorem even_of {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (hS : ∀ X, ∃ A, Q (-(X + A)) = Q (X + A) ∧ Q (-A) = Q A) :
    ∀ X, Q (-X) = Q X := by
  intro X
  obtain ⟨A, h1, h2⟩ := hS X
  have e : X = (X + A) + -A := by abel
  have v1 := secondDifference_mul_eq Q (X + A) (-A)
  have v2 := secondDifference_mul_eq Q (-(X + A)) (-(-A))
  rw [secondDifference_neg_neg hQ, neg_neg, h1, ← h2] at v2
  rw [← e] at v1
  have e2 : -(X + A) + A = -X := by abel
  rw [e2] at v2
  apply Units.ext
  have n0 := (Q 0).ne_zero
  apply mul_right_cancel₀ n0
  rw [← v2, v1]

theorem sq_eq_secondDifference_self_mul_sq {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (hE : ∀ X, Q (-X) = Q X) (X : M) :
    ((Q X : Ωˣ) : Ω) ^ 2 = (bt Q X X : Ω) * (Q 0 : Ω) ^ 2 := by
  have v := secondDifference_mul_eq Q X (-X)
  rw [hE, add_neg_cancel, secondDifference_neg_right hQ] at v
  have u : ((bt Q X X : Ωˣ) : Ω) * ((bt Q X X)⁻¹ : Ωˣ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  linear_combination ((bt Q X X : Ω)) * v - (Q X : Ω) * (Q X : Ω) * u

theorem pow_sq {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (hE : ∀ X, Q (-X) = Q X) (X : M) (a : ℕ) :
    ((Q (a • X) : Ωˣ) : Ω) * (Q 0 : Ω) ^ (a ^ 2) = (Q X : Ω) ^ (a ^ 2) * Q 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hs := secondDifference_mul_eq Q (a • X) X
    rw [secondDifference_nsmul_left hQ, ← succ_nsmul] at hs
    have key : ((bt Q X X : Ωˣ) : Ω) ^ a * (Q 0 : Ω) ^ (2 * a) = (Q X : Ω) ^ (2 * a) := by
      rw [pow_mul, pow_mul, ← mul_pow, sq_eq_secondDifference_self_mul_sq hQ hE X]
    push_cast at hs
    apply mul_right_cancel₀ (Q 0).ne_zero
    linear_combination (-(Q 0 : Ω) ^ ((a + 1) ^ 2)) * hs
      + ((Q 0 : Ω) * Q X * Q (a • X) * (Q 0 : Ω) ^ (a ^ 2)) * key
      + ((Q 0 : Ω) * Q X * (Q X : Ω) ^ (2 * a)) * ih

end PadicSections.G.QuadraticScaling

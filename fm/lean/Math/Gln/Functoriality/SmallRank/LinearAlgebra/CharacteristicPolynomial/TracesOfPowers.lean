import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
section

open Polynomial
open scoped Matrix

namespace LocalGlobalTorsion.T.TracePowerSums
variable {R : Type} [CommRing R]
def cf1 (M : Matrix (Fin 4) (Fin 4) R) : R := M 0 0 + M 1 1 + M 2 2 + M 3 3
def cf2 (M : Matrix (Fin 4) (Fin 4) R) : R := M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 + M 0 0 * M 3 3 - M 0 3 * M 3 0 + M 1 1 * M 2 2 - M 1 2 * M 2 1 + M 1 1 * M 3 3 - M 1 3 * M 3 1 + M 2 2 * M 3 3 - M 2 3 * M 3 2
def cf3 (M : Matrix (Fin 4) (Fin 4) R) : R := M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 + M 0 0 * M 1 1 * M 3 3 - M 0 0 * M 1 3 * M 3 1 - M 0 1 * M 1 0 * M 3 3 + M 0 1 * M 1 3 * M 3 0 + M 0 3 * M 1 0 * M 3 1 - M 0 3 * M 1 1 * M 3 0 + M 0 0 * M 2 2 * M 3 3 - M 0 0 * M 2 3 * M 3 2 - M 0 2 * M 2 0 * M 3 3 + M 0 2 * M 2 3 * M 3 0 + M 0 3 * M 2 0 * M 3 2 - M 0 3 * M 2 2 * M 3 0 + M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1
def charpolyFourthCoeff (M : Matrix (Fin 4) (Fin 4) R) : R := M 0 0 * M 1 1 * M 2 2 * M 3 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2 - M 0 0 * M 1 2 * M 2 1 * M 3 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1 - M 0 1 * M 1 0 * M 2 2 * M 3 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2 + M 0 1 * M 1 2 * M 2 0 * M 3 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0 + M 0 2 * M 1 0 * M 2 1 * M 3 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0 - M 0 3 * M 1 0 * M 2 1 * M 3 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1 + M 0 3 * M 1 1 * M 2 0 * M 3 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0 - M 0 3 * M 1 2 * M 2 0 * M 3 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0

theorem det_fin_four {S : Type} [CommRing S] (A : Matrix (Fin 4) (Fin 4) S) : A.det =
    A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
  - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
  + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
  - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Fin.succAbove]
  ring

theorem cp4 (M : Matrix (Fin 4) (Fin 4) R) : M.charpoly =
    X ^ 4 - C (cf1 M) * X ^ 3 + C (cf2 M) * X ^ 2 - C (cf3 M) * X + C (charpolyFourthCoeff M) := by
  rw [Matrix.charpoly, det_fin_four]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, cf1, cf2, cf3, charpolyFourthCoeff]
  simp
  ring

theorem tr1 (M : Matrix (Fin 4) (Fin 4) R) : M.trace = cf1 M := by
  simp [Matrix.trace, Fin.sum_univ_four, cf1]
theorem tr2 (M : Matrix (Fin 4) (Fin 4) R) : (M ^ 2).trace = cf1 M ^ 2 - 2 * cf2 M := by
  simp [Matrix.trace, Fin.sum_univ_four, cf1, cf2, pow_two, Matrix.mul_apply]
  ring
theorem tr3 (M : Matrix (Fin 4) (Fin 4) R) :
    (M ^ 3).trace = cf1 M ^ 3 - 3 * cf1 M * cf2 M + 3 * cf3 M := by
  simp [Matrix.trace, Fin.sum_univ_four, cf1, cf2, cf3, pow_succ, Matrix.mul_apply]
  ring
theorem tr4 (M : Matrix (Fin 4) (Fin 4) R) : (M ^ 4).trace =
    cf1 M ^ 4 - 4 * cf1 M ^ 2 * cf2 M + 2 * cf2 M ^ 2 + 4 * cf1 M * cf3 M - 4 * charpolyFourthCoeff M := by
  simp [Matrix.trace, Fin.sum_univ_four, cf1, cf2, cf3, charpolyFourthCoeff, pow_succ, Matrix.mul_apply]
  ring
end LocalGlobalTorsion.T.TracePowerSums
end
section

open Polynomial
open scoped Matrix

namespace LocalGlobalTorsion.T.TracePowerSums
variable {R : Type} [CommRing R]

theorem qc {a b c d a' b' c' d' : R}
    (h : (X ^ 4 - C a * X ^ 3 + C b * X ^ 2 - C c * X + C d : R[X]) = X ^ 4 - C a' * X ^ 3 + C b' * X ^ 2 - C c' * X + C d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h3 := congrArg (fun p => coeff p 3) h
  have h2 := congrArg (fun p => coeff p 2) h
  have h1 := congrArg (fun p => coeff p 1) h
  have h0 := congrArg (fun p => coeff p 0) h
  simp [coeff_X, coeff_C, coeff_X_pow] at h3 h2 h1 h0
  exact ⟨h3, h2, h1, h0⟩

theorem trace_pow_four_of_charpoly_split (M : Matrix (Fin 4) (Fin 4) R) (a : Fin 4 → R) (h : M.charpoly = ∏ i, (X - C (a i))) :
    M.trace = ∑ i, a i ∧ (M ^ 2).trace = ∑ i, a i ^ 2 ∧ (M ^ 3).trace = ∑ i, a i ^ 3 ∧
      (M ^ 4).trace = ∑ i, a i ^ 4 := by
  have e : (∏ i, (X - C (a i)) : R[X]) = X ^ 4 - C (a 0 + a 1 + a 2 + a 3) * X ^ 3 +
      C (a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 1 * a 2 + a 1 * a 3 + a 2 * a 3) * X ^ 2 -
      C (a 0 * a 1 * a 2 + a 0 * a 1 * a 3 + a 0 * a 2 * a 3 + a 1 * a 2 * a 3) * X +
      C (a 0 * a 1 * a 2 * a 3) := by
    simp only [Fin.prod_univ_four, map_add, map_mul]
    ring
  rw [cp4, e] at h
  obtain ⟨h1, h2, h3, h4⟩ := qc h
  simp only [Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tr1, h1]
  · rw [tr2, h1, h2]; ring
  · rw [tr3, h1, h2, h3]; ring
  · rw [tr4, h1, h2, h3, h4]; ring

theorem core {t1 d1 t2 d2 y0 y1 y2 y3 : R} (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (q1 : t1 + t2 = y0 + y1 + y2 + y3)
    (q2 : (t1 ^ 2 - 2 * d1) + (t2 ^ 2 - 2 * d2) = y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2)
    (q3 : (t1 ^ 3 - 3 * t1 * d1) + (t2 ^ 3 - 3 * t2 * d2) = y0 ^ 3 + y1 ^ 3 + y2 ^ 3 + y3 ^ 3)
    (q4 : (t1 ^ 4 - 4 * t1 ^ 2 * d1 + 2 * d1 ^ 2) + (t2 ^ 4 - 4 * t2 ^ 2 * d2 + 2 * d2 ^ 2) =
      y0 ^ 4 + y1 ^ 4 + y2 ^ 4 + y3 ^ 4)
    (u0 : IsUnit (y0 ^ 2 - t2 * y0 + d2)) (u1 : IsUnit (y1 ^ 2 - t2 * y1 + d2)) :
    t1 = y0 + y1 ∧ d1 = y0 * y1 := by
  have E2 : t1 * t2 + d1 + d2 = y0 * y1 + y0 * y2 + y0 * y3 + y1 * y2 + y1 * y3 + y2 * y3 := by
    apply h2.mul_left_cancel
    linear_combination (t1 + t2 + (y0 + y1 + y2 + y3)) * q1 - q2
  have K3 : ∀ P E F P' E' F' : R, P = P' → E = E' → P ^ 3 - 3 * P * E + 3 * F = P' ^ 3 - 3 * P' * E' + 3 * F' →
      F = F' := by
    intro P E F P' E' F' a b c
    subst a b
    apply h3.mul_left_cancel
    linear_combination c
  have E3 : t1 * d2 + t2 * d1 = y0 * y1 * y2 + y0 * y1 * y3 + y0 * y2 * y3 + y1 * y2 * y3 :=
    K3 _ _ _ _ _ _ q1 E2 (by linear_combination q3)
  have K4 : ∀ P E F W P' E' F' W' : R, P = P' → E = E' → F = F' →
      P ^ 4 - 4 * P ^ 2 * E + 2 * E ^ 2 + 4 * P * F - 4 * W = P' ^ 4 - 4 * P' ^ 2 * E' + 2 * E' ^ 2 + 4 * P' * F' - 4 * W' →
      W = W' := by
    intro P E F W P' E' F' W' a b c d
    subst a b c
    apply h2.mul_left_cancel
    apply h2.mul_left_cancel
    linear_combination -d
  have E4 : d1 * d2 = y0 * y1 * y2 * y3 := K4 _ _ _ _ _ _ _ _ q1 E2 E3 (by linear_combination q4)
  have Z0 : (y0 ^ 2 - t1 * y0 + d1) * (y0 ^ 2 - t2 * y0 + d2) = 0 := by
    linear_combination -y0 ^ 3 * q1 + y0 ^ 2 * E2 - y0 * E3 + E4
  have Hz := u0.mul_left_eq_zero.1 Z0
  obtain ⟨c, rfl⟩ : ∃ c, t1 = y0 + c := ⟨t1 - y0, by ring⟩
  obtain rfl : d1 = y0 * c := by linear_combination Hz
  have f1 : c + t2 = y1 + y2 + y3 := by linear_combination q1
  have f2 : c * t2 + d2 = y1 * y2 + y1 * y3 + y2 * y3 := by linear_combination E2 - y0 * f1
  have f3 : c * d2 = y1 * y2 * y3 := by linear_combination E3 - y0 * f2
  have Z1 : (y1 - c) * (y1 ^ 2 - t2 * y1 + d2) = 0 := by
    linear_combination -y1 ^ 2 * f1 + y1 * f2 - f3
  have Hc := u1.mul_left_eq_zero.1 Z1
  obtain rfl : c = y1 := by linear_combination -Hc
  exact ⟨rfl, rfl⟩

theorem t2p (a : Matrix (Fin 2) (Fin 2) R) : (a ^ 2).trace = a.trace ^ 2 - 2 * a.det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring
theorem t3p (a : Matrix (Fin 2) (Fin 2) R) : (a ^ 3).trace = a.trace ^ 3 - 3 * a.trace * a.det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  ring
theorem t4p (a : Matrix (Fin 2) (Fin 2) R) :
    (a ^ 4).trace = a.trace ^ 4 - 4 * a.trace ^ 2 * a.det + 2 * a.det ^ 2 := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem two_step [Nontrivial R] (a b : Matrix (Fin 2) (Fin 2) R) (y : Fin 4 → R) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (p1 : a.trace + b.trace = ∑ i, y i) (p2 : (a ^ 2).trace + (b ^ 2).trace = ∑ i, y i ^ 2)
    (p3 : (a ^ 3).trace + (b ^ 3).trace = ∑ i, y i ^ 3) (p4 : (a ^ 4).trace + (b ^ 4).trace = ∑ i, y i ^ 4)
    (u0 : IsUnit (b.charpoly.eval (y 0))) (u1 : IsUnit (b.charpoly.eval (y 1))) :
    a.charpoly = (X - C (y 0)) * (X - C (y 1)) := by
  rw [t2p, t2p] at p2
  rw [t3p, t3p] at p3
  rw [t4p, t4p] at p4
  simp only [Fin.sum_univ_four] at p1 p2 p3 p4
  have ev : ∀ s, b.charpoly.eval s = s ^ 2 - b.trace * s + b.det := fun s => by
    rw [Matrix.charpoly_fin_two]; simp
  rw [ev] at u0 u1
  obtain ⟨e1, e2⟩ := core h2 h3 p1 p2 p3 p4 u0 u1
  rw [Matrix.charpoly_fin_two, e1, e2]
  simp only [map_add, map_mul]
  ring
end LocalGlobalTorsion.T.TracePowerSums
end
section

namespace DerivedPatching.TraceCoefficientReduction
variable {R : Type} [CommRing R]

theorem coef {t1 d1 t2 d2 y0 y1 s d : R} (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (q1 : t1 + t2 = y0 + y1 + s)
    (q2 : (t1 ^ 2 - 2 * d1) + (t2 ^ 2 - 2 * d2) = y0 ^ 2 + y1 ^ 2 + (s ^ 2 - 2 * d))
    (q3 : (t1 ^ 3 - 3 * t1 * d1) + (t2 ^ 3 - 3 * t2 * d2) = y0 ^ 3 + y1 ^ 3 + (s ^ 3 - 3 * s * d))
    (q4 : (t1 ^ 4 - 4 * t1 ^ 2 * d1 + 2 * d1 ^ 2) + (t2 ^ 4 - 4 * t2 ^ 2 * d2 + 2 * d2 ^ 2) =
      y0 ^ 4 + y1 ^ 4 + (s ^ 4 - 4 * s ^ 2 * d + 2 * d ^ 2)) :
    t1 * t2 + d1 + d2 = y0 * y1 + (y0 + y1) * s + d ∧ t1 * d2 + t2 * d1 = y0 * y1 * s + (y0 + y1) * d ∧
      d1 * d2 = y0 * y1 * d := by
  have E2 : t1 * t2 + d1 + d2 = y0 * y1 + (y0 + y1) * s + d := by
    apply h2.mul_left_cancel
    linear_combination (t1 + t2 + (y0 + y1 + s)) * q1 - q2
  have K3 : ∀ P E F P' E' F' : R, P = P' → E = E' → P ^ 3 - 3 * P * E + 3 * F = P' ^ 3 - 3 * P' * E' + 3 * F' →
      F = F' := by
    intro P E F P' E' F' a b c
    subst a b
    apply h3.mul_left_cancel
    linear_combination c
  have E3 : t1 * d2 + t2 * d1 = y0 * y1 * s + (y0 + y1) * d :=
    K3 _ _ _ _ _ _ q1 E2 (by linear_combination q3)
  have K4 : ∀ P E F W P' E' F' W' : R, P = P' → E = E' → F = F' →
      P ^ 4 - 4 * P ^ 2 * E + 2 * E ^ 2 + 4 * P * F - 4 * W = P' ^ 4 - 4 * P' ^ 2 * E' + 2 * E' ^ 2 + 4 * P' * F' - 4 * W' →
      W = W' := by
    intro P E F W P' E' F' W' a b c d
    subst a b c
    apply h2.mul_left_cancel
    apply h2.mul_left_cancel
    linear_combination -d
  have E4 : d1 * d2 = y0 * y1 * d := K4 _ _ _ _ _ _ _ _ q1 E2 E3 (by linear_combination q4)
  exact ⟨E2, E3, E4⟩

theorem red_unit {K : Type} [Field K] {t1 d1 t2 d2 y0 y1 β : K} (E1 : t1 + t2 = y0 + y1 + (β + β))
    (E2 : t1 * t2 + d1 + d2 = y0 * y1 + (y0 + y1) * (β + β) + β ^ 2)
    (E3 : t1 * d2 + t2 * d1 = y0 * y1 * (β + β) + (y0 + y1) * β ^ 2)
    (E4 : d1 * d2 = y0 * y1 * β ^ 2) (ua : β ^ 2 - t1 * β + d1 ≠ 0) : t2 = β + β ∧ d2 = β ^ 2 := by
  have Z : (β ^ 2 - t1 * β + d1) * (β ^ 2 - t2 * β + d2) = 0 := by
    linear_combination -β ^ 3 * E1 + β ^ 2 * E2 - β * E3 + E4
  have hB : β ^ 2 - t2 * β + d2 = 0 := (mul_eq_zero.1 Z).resolve_left ua
  have Z' : (β ^ 2 - t1 * β + d1) * (β + β - t2) + (β + β - t1) * (β ^ 2 - t2 * β + d2) = 0 := by
    linear_combination -3 * β ^ 2 * E1 + 2 * β * E2 - E3
  rw [hB, mul_zero, add_zero] at Z'
  have ht : t2 = β + β := (sub_eq_zero.1 ((mul_eq_zero.1 Z').resolve_left ua)).symm
  subst ht
  exact ⟨rfl, by linear_combination hB⟩

theorem fin2 {t1 d1 t2 d2 y0 y1 s d : R} (q1 : t1 + t2 = y0 + y1 + s)
    (E2 : t1 * t2 + d1 + d2 = y0 * y1 + (y0 + y1) * s + d)
    (E3 : t1 * d2 + t2 * d1 = y0 * y1 * s + (y0 + y1) * d) (E4 : d1 * d2 = y0 * y1 * d)
    (u0 : IsUnit (y0 ^ 2 - t2 * y0 + d2)) (u1 : IsUnit (y1 ^ 2 - t2 * y1 + d2)) :
    t1 = y0 + y1 ∧ d1 = y0 * y1 := by
  have Z0 : (y0 ^ 2 - t1 * y0 + d1) * (y0 ^ 2 - t2 * y0 + d2) = 0 := by
    linear_combination -y0 ^ 3 * q1 + y0 ^ 2 * E2 - y0 * E3 + E4
  have Hz := u0.mul_left_eq_zero.1 Z0
  obtain ⟨c, rfl⟩ : ∃ c, t1 = y0 + c := ⟨t1 - y0, by ring⟩
  obtain rfl : d1 = y0 * c := by linear_combination Hz
  have f1 : c + t2 = y1 + s := by linear_combination q1
  have f2 : c * t2 + d2 = y1 * s + d := by linear_combination E2 - y0 * f1
  have f3 : c * d2 = y1 * d := by linear_combination E3 - y0 * f2
  have Z1 : (y1 - c) * (y1 ^ 2 - t2 * y1 + d2) = 0 := by
    linear_combination -y1 ^ 2 * f1 + y1 * f2 - f3
  have Hc := u1.mul_left_eq_zero.1 Z1
  obtain rfl : c = y1 := by linear_combination -Hc
  exact ⟨rfl, rfl⟩
end DerivedPatching.TraceCoefficientReduction
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
def Cmp (T : CompleteNoetherianLocalAlgebra E) {B : Type} [CommRing B] (u : Ol l →+* B) (v : T.R →+* B) : Prop :=
  ∀ o : OE E, u ⟨o, o.2.2⟩ = v (algebraMap _ T.R o)
def SatisfiesPointRelations (T : CompleteNoetherianLocalAlgebra E) {X J : Type} (x : X → T.R) (val : J → X → Ol l) : Prop :=
  ∀ (B : Type) [CommRing B] (u : Ol l →+* B) (v : T.R →+* B), Cmp T u v → ∀ Q : MvPolynomial X (Ol l),
    (∀ j, MvPolynomial.eval (val j) Q = 0) → MvPolynomial.eval₂ u (fun a => v (x a)) Q = 0
def Rsd (T : CompleteNoetherianLocalAlgebra E) (a : T.R) (c : kl l) : Prop := ∃ o : OE E, a - algebraMap _ T.R o ∈ maximalIdeal T.R ∧ rs E o = c
def LcOn (H : Subgroup G) {A : Type} (f : G → A) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, ∀ u ∈ H, u ∈ Gal N → f (g * u) = f g
def IsRightInvariantOn (H N : Subgroup G) {A : Type} (f : G → A) : Prop := ∀ g ∈ H, ∀ n ∈ N, f (g * n) = f g
def Dns (H : Subgroup G) {I : Type} (fr : I → G) (s : Set I) : Prop :=
  (∀ i ∈ s, fr i ∈ H) ∧ (H : Set G) ⊆ closure (fr '' s)
structure Fam (H : Subgroup G) (T : CompleteNoetherianLocalAlgebra E) (n : ℕ) {X : Type} (x : X → T.R) (t : G → T.R) {J : Type}
    (r : J → Rep n (Ol l)) (val : J → X → Ol l) : Prop where
  fin : Finite J
  rep : ∀ j, IsRep H (r j)
  clo : SatisfiesPointRelations T (Sum.elim x fun g : H => t g) fun j => Sum.elim (val j) fun g : H => (r j g).val.trace
  mx : ∀ j a, Rsd T (x a) (residue _ (val j a))
  mt : ∀ j, ∀ g ∈ H, Rsd T (t g) (residue _ (r j g).val.trace)
  lc : LcOn H t
def Std (k : Fld) (T : CompleteNoetherianLocalAlgebra E) : Prop := FiniteDimensional ℚ k ∧ FiniteDimensional ℚ_[l] E ∧ Finite T.R ∧ 4 < l
def Quo (H : Subgroup G) (T : CompleteNoetherianLocalAlgebra E) {n a : ℕ} {X : Type} (x : X → T.R) {J : Type} (r : J → Rep n (Ol l))
    (val : J → X → Ol l) (ρ : Rep a T.R) : Prop :=
  ∀ (B : Type) [CommRing B] (u : Ol l →+* B) (v : T.R →+* B), Cmp T u v → ∀ y : G →₀ MvPolynomial X (Ol l),
    (∀ g ∈ y.support, g ∈ H) → (∀ j, (y.sum fun g Q => MvPolynomial.eval (val j) Q • (r j g).val) = 0) →
    (y.sum fun g Q => MvPolynomial.eval₂ u (fun a => v (x a)) Q • (ρ g).val.map v) = 0
def Srj (H : Subgroup G) {A : Type} [CommRing A] {a : ℕ} (ρ₁ ρ₂ : Rep a A) : Prop :=
  ∀ M₁ M₂ : Matrix (Fin a) (Fin a) A, ∃ y : G →₀ A, (∀ g ∈ y.support, g ∈ H) ∧
    (y.sum fun g c => c • (ρ₁ g).val) = M₁ ∧ (y.sum fun g c => c • (ρ₂ g).val) = M₂
structure Blk (H : Subgroup G) (T : CompleteNoetherianLocalAlgebra E) (t : G → T.R) (ρ₁ ρ₂ : Rep 2 T.R) : Prop where
  h₁ : IsHom H ρ₁
  h₂ : IsHom H ρ₂
  tr : ∀ g ∈ H, t g = (ρ₁ g).val.trace + (ρ₂ g).val.trace
  srj : Srj H ρ₁ ρ₂
def TaylorWilesSplitCondition (k : Fld) (P : Ideal Zb) (φ : G) (α β : OE E) (A : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 A.R) (d₁ d₂ : G → A.R) : Prop :=
  ∃ e : Matrix (Fin 2) (Fin 2) A.R, e * e = e ∧ e.trace = 1 ∧ (∀ g ∈ loc k P, (ρ g).val * e = e * (ρ g).val) ∧
    (∀ g ∈ Ine P ⊓ Gal k, (ρ g).val = d₁ g • e + d₂ g • (1 - e)) ∧
    ∀ i j, ((ρ φ).val - (algebraMap _ A.R α • e + algebraMap _ A.R β • (1 - e))) i j ∈ maximalIdeal A.R
def Ihc (k : Fld) (P : Ideal Zb) {A : Type} [CommRing A] (ρ : Rep 2 A) (c₁ c₂ : G → A) : Prop :=
  ∀ g ∈ Ine P ⊓ Gal k, (ρ g).val.charpoly = (Polynomial.X - Polynomial.C (c₁ g)) * (Polynomial.X - Polynomial.C (c₂ g))
def Cov (H : Subgroup G) {n : ℕ} (ρb : Rep n (kl l)) (S : Rep n (Ol l) → Prop) (A : CompleteNoetherianLocalAlgebra E) (ρ : Rep n A.R) : Prop :=
  ∃ (C : CompleteNoetherianLocalAlgebra E) (f : C.R →ₐ[OE E] A.R) (σ : Rep n C.R), Function.Surjective f ∧ Module.Finite (OE E) C.R ∧
    IsLift E H ρb (maximalIdeal C.R) σ ∧ (∀ g ∈ H, push (f : C.R →+* A.R) σ g = ρ g) ∧
    (∀ c : C.R, (∀ y : PolarisedDeformation.Pt C, y c = 0) → c = 0) ∧
    ∀ (y : PolarisedDeformation.Pt C) (s : Rep n (Ol l)), IsPt H σ (y : C.R →+* Ql l) s → S s
def twistAux₂ {A : Type} [CommRing A] {n : ℕ} (θ : G → Aˣ) (ρ : Rep n A) : Rep n A := fun g => θ g • ρ g

namespace T
def Ext : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (T : CompleteNoetherianLocalAlgebra E) (n : ℕ) (X I J : Type) [Finite J]
  (x : X → T.R) (fr : I → G) (s : Set I) (c : I → T.R) (r : J → Rep n (Ol l)) (val : J → X → Ol l), Std k T →
  Dns (Gal k) fr s → (∀ j, IsRep (Gal k) (r j)) →
  SatisfiesPointRelations T (Sum.elim x fun i : s => c i) (fun j => Sum.elim (val j) fun i : s => (r j (fr i)).val.trace) →
  ∃ (t : G → T.R) (J' : Set J), (∀ i ∈ s, t (fr i) = c i) ∧ Fam (Gal k) T n x t (fun j : J' => r j) fun j => val j
structure Run (H : Subgroup G) {A I : Type} [CommRing A] (fr : I → G) (a b : I → A) (s : Set I) (θ θ' : G → Aˣ)
    (t : G → A) : Prop where
  lθ : LcOn H θ
  lθ' : LcOn H θ'
  lt : LcOn H t
  eq : ∀ i ∈ s, t (fr i) = θ (fr i) * a i + θ' (fr i) * b i
def Sep : Prop := ∀ (k : Fld) (A I : Type) [CommRing A] (fr : I → G) (a b : I → A) (s : Fin 4 → Set I)
  (θ θ' : Fin 4 → G → Aˣ) (t : Fin 4 → G → A) (N' N'' : Subgroup G), FiniteDimensional ℚ k → N' ≤ Gal k → N'' ≤ Gal k →
  (∀ g ∈ Gal k, ∀ n ∈ N', g * n * g⁻¹ ∈ N') → (∀ g ∈ Gal k, ∀ n ∈ N'', g * n * g⁻¹ ∈ N'') →
  (∀ i, Run (Gal k) fr a b (s i) (θ i) (θ' i) (t i)) → Dns (Gal k) fr (⋂ i, s i) →
  (∀ i, i < 2 → IsRightInvariantOn (Gal k) N'' (θ i) ∧ IsRightInvariantOn (Gal k) N'' (θ' i) ∧ IsRightInvariantOn (Gal k) N'' (t i)) →
  (∀ i, 2 ≤ i → IsRightInvariantOn (Gal k) N' (θ i) ∧ IsRightInvariantOn (Gal k) N' (θ' i) ∧ IsRightInvariantOn (Gal k) N' (t i)) →
  (∀ g ∈ Gal k, ∃ n ∈ N', IsUnit ((θ 0 (g * n) * θ' 1 (g * n) : Aˣ) - (θ 1 (g * n) * θ' 0 (g * n) : Aˣ) : A)) →
  (∀ g ∈ Gal k, ∃ n ∈ N'', IsUnit ((θ 2 (g * n) * θ' 3 (g * n) : Aˣ) - (θ 3 (g * n) * θ' 2 (g * n) : Aˣ) : A)) →
  ∃ a₀ b₀ : G → A, LcOn (Gal k) a₀ ∧ LcOn (Gal k) b₀ ∧
    (∀ N ≤ Gal k, (∀ g ∈ Gal k, ∀ n ∈ N, g * n * g⁻¹ ∈ N) →
      (∀ i, IsRightInvariantOn (Gal k) N (θ i) ∧ IsRightInvariantOn (Gal k) N (θ' i) ∧ IsRightInvariantOn (Gal k) N (t i)) → IsRightInvariantOn (Gal k) N a₀ ∧ IsRightInvariantOn (Gal k) N b₀) ∧
    ∀ (s₅ : Set I) (θ₅ θ₅' : G → Aˣ) (t₅ : G → A), Run (Gal k) fr a b s₅ θ₅ θ₅' t₅ → Dns (Gal k) fr (s₅ ∩ ⋂ i, s i) →
      IsRightInvariantOn (Gal k) N' θ₅ → IsRightInvariantOn (Gal k) N' θ₅' → IsRightInvariantOn (Gal k) N' t₅ → ∀ g ∈ Gal k, t₅ g = θ₅ g * a₀ g + θ₅' g * b₀ g
def Spl : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (T : CompleteNoetherianLocalAlgebra E) (t f f' : G → T.R) (J : Type)
  (r : J → Rep 4 (Ol l)) (τ : G) (ζ : OE E) (N : ℕ) (H₀ : Subgroup G) (ρb : Rep 2 (kl l)), Std k T →
  Fam (Gal k) T 4 (Empty.elim : Empty → T.R) t r (fun _ => Empty.elim) → (∀ g ∈ Gal k, t g = f g + f' g) → τ ∈ Gal k →
  IsPrimitiveRoot ζ N → 1 < N → ¬ l ∣ N → LcOn (Gal k) f → f 1 = 2 →
  (∀ g ∈ Gal k, ∀ h ∈ Gal k, f (g * (h * τ * h⁻¹)) = algebraMap _ T.R ζ * f g ∧ f' (g * (h * τ * h⁻¹)) = f' g) →
  H₀ ≤ Gal k → Over E H₀ ρb → Irr H₀ ρb → (∀ g ∈ H₀, Rsd T (f g) (ρb g).val.trace) →
  ∃ ρ : Rep 2 T.R, IsHom (Gal k) ρ ∧ Cont (Gal k) (maximalIdeal T.R) ρ ∧ IsLift E H₀ ρb (maximalIdeal T.R) ρ ∧
    ∀ g ∈ Gal k, (ρ g).val.trace = f g
def SurjectiveOfResidualTraceNe : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (T : CompleteNoetherianLocalAlgebra E) (a : ℕ) (H H₀ : Subgroup G) (ρ₁ ρ₂ : Rep a T.R)
  (ρb₁ ρb₂ : Rep a (kl l)), FiniteDimensional ℚ_[l] E → H₀ ≤ H → IsHom H ρ₁ → IsHom H ρ₂ →
  IsLift E H₀ ρb₁ (maximalIdeal T.R) ρ₁ → IsLift E H₀ ρb₂ (maximalIdeal T.R) ρ₂ → Irr H₀ ρb₁ → Irr H₀ ρb₂ →
  (∃ g ∈ H, IsUnit ((ρ₁ g).val.trace - (ρ₂ g).val.trace)) → Srj H ρ₁ ρ₂
def QuoOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (T : CompleteNoetherianLocalAlgebra E) (n : ℕ) (X J : Type) (x : X → T.R) t
  (r : J → Rep n (Ol l)) val (ρ₁ ρ₂ : Rep 2 T.R), Std k T → Fam (Gal k) T n x t r val → Blk (Gal k) T t ρ₁ ρ₂ →
  Quo (Gal k) T x r val ρ₁ ∧ Quo (Gal k) T x r val ρ₂ ∧
    ∀ g ∈ Gal k, (∀ j, r j g = 1) → ρ₁ g = 1 ∧ ρ₂ g = 1
def InertiaCharacterCoordinates : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) [NumberField k] (T : CompleteNoetherianLocalAlgebra E) (X J : Type) (x : X → T.R) t
  (r : J → Rep 4 (Ol l)) val (ρ₁ ρ₂ : Rep 2 T.R) (w : TameTaylorWilesSystems.Pl k) (P : Ideal Zb) (φ : G) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ)
  (α : Fin 4 → OE E) (D : Fin 2 → G → X), Std k T → Fam (Gal k) T 4 x t r val → Blk (Gal k) T t ρ₁ ρ₂ →
  Cont (Gal k) (maximalIdeal T.R) ρ₁ → TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P → TameTaylorWilesSystems.Unif ϖ → φ ∈ loc k P → TameTaylorWilesSystems.rc w P φ = ϖ →
  (Function.Injective fun i => rs E (α i)) →
  (∀ j, ∃ χ c, TameTaylorWilesSystems.PSg w P (r j) ϖ χ c ∧ (∀ i, ‖c i - α i‖ < 1) ∧ ∀ g ∈ Ine P ⊓ Gal k,
    χ 0 (TameTaylorWilesSystems.rc w P g) = val j (D 0 g) ∧ χ 1 (TameTaylorWilesSystems.rc w P g) = val j (D 1 g)) →
  (ρ₁ φ).val.trace - algebraMap _ T.R (α 0 + α 1) ∈ maximalIdeal T.R →
  (ρ₁ φ).val.det - algebraMap _ T.R (α 0 * α 1) ∈ maximalIdeal T.R →
  TaylorWilesSplitCondition k P φ (α 0) (α 1) T ρ₁ (fun g => x (D 0 g)) fun g => x (D 1 g)
def IhOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (T : CompleteNoetherianLocalAlgebra E) (X J : Type) (x : X → T.R) t
  (r : J → Rep 4 (Ol l)) val (ρ₁ ρ₂ : Rep 2 T.R) (g : G) (D : Fin 4 → X), Std k T → Fam (Gal k) T 4 x t r val →
  Blk (Gal k) T t ρ₁ ρ₂ → g ∈ Gal k →
  (∀ j, (r j g).val.charpoly = ∏ i, (Polynomial.X - Polynomial.C (val j (D i)))) →
  (∀ i ∈ ({0, 1} : Set (Fin 4)), IsUnit ((ρ₂ g).val.charpoly.eval (x (D i)))) →
  (∀ i ∈ ({2, 3} : Set (Fin 4)), IsUnit ((ρ₁ g).val.charpoly.eval (x (D i)))) →
  (ρ₁ g).val.charpoly = (Polynomial.X - Polynomial.C (x (D 0))) * (Polynomial.X - Polynomial.C (x (D 1)))
def FLt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (T : CompleteNoetherianLocalAlgebra E) (n a h : ℕ) (J : Type) [Finite J]
  (r : J → Rep n (Ol l)) (P : Ideal Zb) (ρb : Rep a (kl l)) (ρ : Rep a T.R), Std k T → 4 * h + 7 ≤ l → At l k P →
  Dec P ≤ Gal k → (∀ j, IsRep (loc k P) (r j) ∧ TameTaylorWilesSystems.Box n h k P (r j)) → IsLift E (loc k P) ρb (maximalIdeal T.R) ρ →
  Quo (loc k P) T (Empty.elim : Empty → T.R) r (fun _ => Empty.elim) ρ → Cov (loc k P) ρb (TameTaylorWilesSystems.Box a h k P) T ρ
def FontaineLaffailleUntwist : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (T : CompleteNoetherianLocalAlgebra E) (P : Ideal Zb)
  (ρb ρb' : Rep 2 (kl l)) (ρ : Rep 2 T.R) (ψ : G → (OE E)ˣ) (ψ₁ : Rep 1 (Ol l)), C < l → Std k T → At l k P →
  Dec P ≤ Gal k → IsRep (loc k P) ψ₁ → (∀ g, (gen ψ₁ g).val 0 0 = ((ψ g : OE E) : Ql l)) → TameTaylorWilesSystems.Box 1 2 k P ψ₁ →
  IsLift E (loc k P) ρb (maximalIdeal T.R) ρ → (∀ g, (ρb' g).val = rs E (ψ g) • (ρb g).val) →
  (∃ s ∈ Lifts (loc k P) ρb, TameTaylorWilesSystems.Box 2 1 k P s ∧ PadicHodge.D.dR 2 l k P s fun _ => {0, 1}) →
  Cov (loc k P) ρb' (TameTaylorWilesSystems.Box 2 3 k P) T (twistAux₂ (fun g => Units.map (algebraMap (OE E) T.R).toMonoidHom (ψ g)) ρ) →
  Cov (loc k P) ρb (fun s => TameTaylorWilesSystems.Box 2 1 k P s ∧ PadicHodge.D.dR 2 l k P s fun _ => {0, 1}) T ρ
end T
end LocalGlobalTorsion
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace LocalGlobalTorsion.T.CrystallineUntwisting
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem val_twist₂ {A : Type} [CommRing A] (θ : G → Aˣ) (ρ : Rep n A) (g : G) :
    (twistAux₂ θ ρ g).val = (θ g : A) • (ρ g).val := rfl

theorem alg_mem (C : CompleteNoetherianLocalAlgebra E) (N : ℕ) (x : OE E) (h : ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ N) :
    algebraMap (OE E) C.R x ∈ maximalIdeal C.R ^ N := by
  have l0 := pow_ne_zero N (norm_natCast_lt_one_and_ne_zero (l := l)).2
  let c : OE E := ⟨(x : Ql l) / (l : Ql l) ^ N, E.div_mem x.2.1 (pow_mem (natCast_mem E l) N), mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ h (by positivity))⟩
  have e : x = c * (l : OE E) ^ N := Subtype.ext (by simp [c, div_mul_cancel₀ _ l0])
  rw [e, map_mul, map_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow
    (by simpa using C.lam (l : OE E) (by simpa using norm_natCast_lt_one_and_ne_zero.1)) N)

theorem near_one {H : Subgroup G} {a : G → (OE E)ˣ} (ha : IsHom H a)
    (hc : ContinuousOn (fun g => ((a g : OE E) : Ql l)) H) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H → ‖((a g : OE E) : Ql l) - 1‖ < ε := by
  have h1 : a 1 = 1 := by
    have := ha 1 H.one_mem 1 H.one_mem
    simpa using this
  obtain ⟨U, hU, s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (Filter.mem_map.1 (hc 1 H.one_mem (Metric.ball_mem_nhds _ hε)))
  refine ⟨U, hU, fun g x y => ?_⟩
  have := s ⟨x, y⟩
  simpa [h1, dist_eq_norm] using this

theorem lift_tw (C : CompleteNoetherianLocalAlgebra E) {H : Subgroup G} (a : G → (OE E)ˣ) (ha : IsHom H a)
    (hc : ContinuousOn (fun g => ((a g : OE E) : Ql l)) H) {σ' : Rep n C.R} {ρb ρb' : Rep n (kl l)}
    (L : IsLift E H ρb' (maximalIdeal C.R) σ') (hr : ∀ g ∈ H, (ρb g).val = rs E (a g) • (ρb' g).val) :
    IsLift E H ρb (maximalIdeal C.R)
      (twistAux₂ (fun g => Units.map (algebraMap (OE E) C.R).toMonoidHom (a g)) σ') := by
  refine ⟨fun x hx y hy => Units.ext ?_, fun N => ?_, fun g hg i j => ?_⟩
  · simp only [val_twist₂, Units.val_mul, L.hom x hx y hy, ha x hx y hy, map_mul]
    rw [smul_mul_smul_comm]
  · obtain ⟨U₁, h₁, b₁⟩ := L.cont N
    obtain ⟨U₂, h₂, b₂⟩ := near_one ha hc (ε := ‖(l : Ql l)‖ ^ N)
      (pow_pos (norm_pos_iff.2 (norm_natCast_lt_one_and_ne_zero (l := l)).2) N)
    refine ⟨U₁ ∩ U₂, Filter.inter_mem h₁ h₂, fun g x y i j => ?_⟩
    have c1 := b₁ g x.1 y i j
    have c2 : algebraMap _ C.R ((a g : OE E) - 1) ∈ maximalIdeal C.R ^ N :=
      alg_mem C N _ (by simpa using (b₂ g x.2 y).le)
    have e : ((twistAux₂ (fun g => Units.map (algebraMap (OE E) C.R).toMonoidHom (a g)) σ' g).val - 1) i j =
        algebraMap _ C.R (a g : OE E) * ((σ' g).val - 1) i j +
          (if i = j then algebraMap _ C.R ((a g : OE E) - 1) else 0) := by
      simp only [val_twist₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sub, map_one,
        Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
      split_ifs <;> ring
    rw [e]
    refine add_mem (Ideal.mul_mem_left _ _ c1) ?_
    split_ifs
    · exact c2
    · exact zero_mem _
  · obtain ⟨o, h1, h2⟩ := L.red g hg i j
    refine ⟨(a g : OE E) * o, ?_, ?_⟩
    · have : (twistAux₂ (fun g => Units.map (algebraMap (OE E) C.R).toMonoidHom (a g)) σ' g).val i j -
          algebraMap _ C.R ((a g : OE E) * o) = algebraMap _ C.R (a g : OE E) * ((σ' g).val i j - algebraMap _ C.R o) := by
        simp only [val_twist₂, Matrix.smul_apply, smul_eq_mul, map_mul, mul_sub,
          Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
      rw [this]
      exact Ideal.mul_mem_left _ _ h1
    · rw [hr g hg, map_mul, h2]
      rfl
end LocalGlobalTorsion.T.CrystallineUntwisting
end
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace LocalGlobalTorsion.T
namespace QuotientInclusionSum
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

noncomputable def incl (E : Cf l) : OE E →+* Ol l :=
  Subring.inclusion (T := (Ol l).toSubring) inf_le_right

theorem incl_coe (o : OE E) : ((incl E o : Ol l) : Ql l) = o := rfl

theorem isPrincipalIdealRing_coefficientRing (fd : FiniteDimensional ℚ_[l] E) : IsPrincipalIdealRing (OE E) := by
  have := noethO fd
  have : ValuationRing (OE E) := ValuationRing.iff_dvd_total.2 ⟨fun a b => by
    by_cases ha : (a : Ql l) = 0
    · exact .inr (by rw [show a = 0 from Subtype.ext ha]; exact dvd_zero _)
    by_cases hb : (b : Ql l) = 0
    · exact .inl (by rw [show b = 0 from Subtype.ext hb]; exact dvd_zero _)
    exact (le_total _ _).imp (dvd_of_norm ha) (dvd_of_norm hb)⟩
  exact IsPrincipalIdealRing.of_isNoetherianRing_of_isBezout

theorem incl_local (E : Cf l) : IsLocalHom (incl E) := ⟨fun o ho => by
  rw [unit_iff]
  intro h
  have h0 : residue (Ol l) (incl E o) = 0 := res_iff.2 h
  exact (ho.map (residue (Ol l))).ne_zero h0⟩

end QuotientInclusionSum

open QuotientInclusionSum in
theorem exists_inj {l : ℕ} [Fact l.Prime] {E : Cf l} (T : CompleteNoetherianLocalAlgebra E) (fd : FiniteDimensional ℚ_[l] E) :
    ∃ (B : Type) (_ : CommRing B) (u : Ol l →+* B) (v : T.R →+* B), Cmp T u v ∧ Function.Injective v := by
  letI : Algebra (OE E) (Ol l) := (incl E).toAlgebra
  have := isPrincipalIdealRing_coefficientRing fd
  have hl : IsLocalHom (algebraMap (OE E) (Ol l)) := incl_local E
  have : Module.IsTorsionFree (OE E) (Ol l) := ⟨fun r hr a b h => by
    have hr0 : r ≠ 0 := hr.ne_zero
    have h1 : incl E r ≠ 0 := fun e => hr0 (Subtype.ext (by simpa [incl_coe] using congrArg (fun x : Ol l => (x : Ql l)) e))
    exact mul_left_cancel₀ h1 h⟩
  have : Module.FaithfullyFlat (OE E) (Ol l) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨Ol l ⊗[OE E] T.R, inferInstance, Algebra.TensorProduct.includeLeftRingHom,
    (Algebra.TensorProduct.includeRight : T.R →ₐ[OE E] Ol l ⊗[OE E] T.R).toRingHom, fun o => ?_, ?_⟩
  · have e : (⟨o, o.2.2⟩ : Ol l) = o • (1 : Ol l) := by
      rw [Algebra.smul_def, mul_one]; rfl
    simp only [Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one, e,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := OE E) (B := Ol l) T.R
end LocalGlobalTorsion.T
end
section

open CharactersWithLocalConditions

noncomputable section
namespace LocalGlobalTorsion
namespace LocallyConstantGluing₂

section grp
variable {Γ V : Type} [Group Γ]

theorem glue (H N' N'' : Subgroup Γ) (Ω' Ω'' : Set Γ) (c' c'' : Γ → V) (h1 : N' ≤ H) (h2 : N'' ≤ H)
    (nr : ∀ g ∈ H, ∀ n ∈ N', g * n * g⁻¹ ∈ N')
    (o1 : ∀ g ∈ H, ∀ n ∈ N'', g ∈ Ω' → g * n ∈ Ω') (o2 : ∀ g ∈ H, ∀ n ∈ N', g ∈ Ω'' → g * n ∈ Ω'')
    (i1 : ∀ g ∈ H, ∀ n ∈ N'', c' (g * n) = c' g) (i2 : ∀ g ∈ H, ∀ n ∈ N', c'' (g * n) = c'' g)
    (ag : ∀ g ∈ H, g ∈ Ω' → g ∈ Ω'' → c' g = c'' g) (cv : ∀ g ∈ H, ∃ n ∈ N'', g * n ∈ Ω'') :
    ∀ g ∈ H, ∀ m ∈ N', g ∈ Ω' → g * m ∈ Ω' → c' (g * m) = c' g := by
  intro g hg m hm o hm'
  obtain ⟨n, hn, hn2⟩ := cv g hg
  have hnH := h2 hn
  have hmH := h1 hm
  have w : n⁻¹ * m * n ∈ N' := by simpa using nr n⁻¹ (H.inv_mem hnH) m hm
  have e : g * n * (n⁻¹ * m * n) = g * m * n := by group
  have gm := H.mul_mem hg hmH
  have gn := H.mul_mem hg hnH
  have a1 : g * n ∈ Ω' := o1 g hg n hn o
  have a2 : g * m * n ∈ Ω' := o1 _ gm n hn hm'
  have a3 : g * m * n ∈ Ω'' := by rw [← e]; exact o2 _ gn _ w hn2
  calc c' (g * m) = c' (g * m * n) := (i1 _ gm n hn).symm
    _ = c'' (g * m * n) := ag _ (H.mul_mem gm hnH) a2 a3
    _ = c'' (g * n * (n⁻¹ * m * n)) := by rw [e]
    _ = c'' (g * n) := i2 _ gn _ w
    _ = c' (g * n) := (ag _ gn a1 hn2).symm
    _ = c' g := i1 g hg n hn

theorem exists_extension_by_translation (H N' : Subgroup Γ) (Ω' : Set Γ) (c' : Γ → V) (h1 : N' ≤ H)
    (W : ∀ g ∈ H, ∀ m ∈ N', g ∈ Ω' → g * m ∈ Ω' → c' (g * m) = c' g) :
    ∃ c₀ : Γ → V, ∀ g ∈ H, ∀ n ∈ N', g * n ∈ Ω' → c₀ g = c' (g * n) := by
  classical
  refine ⟨fun g => if h : ∃ n ∈ N', g * n ∈ Ω' then c' (g * h.choose) else c' g, fun g hg n hn o => ?_⟩
  have h : ∃ n ∈ N', g * n ∈ Ω' := ⟨n, hn, o⟩
  obtain ⟨q1, q2⟩ := h.choose_spec
  simp only [dif_pos h]
  have e : g * h.choose * (h.choose⁻¹ * n) = g * n := by group
  have := W _ (H.mul_mem hg (h1 q1)) (h.choose⁻¹ * n) (N'.mul_mem (N'.inv_mem q1) hn) q2 (by rw [e]; exact o)
  rw [e] at this
  exact this.symm

theorem extension_invariant (H N' N : Subgroup Γ) (Ω' : Set Γ) (c' c₀ : Γ → V) (h1 : N' ≤ H)
    (sp : ∀ g ∈ H, ∀ n ∈ N', g * n ∈ Ω' → c₀ g = c' (g * n)) (cv : ∀ g ∈ H, ∃ n ∈ N', g * n ∈ Ω')
    (hN : N ≤ H) (nr : ∀ g ∈ H, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (oN : ∀ g ∈ H, ∀ n ∈ N, g ∈ Ω' → g * n ∈ Ω') (iN : ∀ g ∈ H, ∀ n ∈ N, c' (g * n) = c' g) :
    ∀ g ∈ H, ∀ u ∈ N, c₀ (g * u) = c₀ g := by
  intro g hg u hu
  obtain ⟨n, hn, o⟩ := cv g hg
  have w : n⁻¹ * u * n ∈ N := by simpa using nr n⁻¹ (H.inv_mem (h1 hn)) u hu
  have e : g * n * (n⁻¹ * u * n) = g * u * n := by group
  have gn := H.mul_mem hg (h1 hn)
  have o' : g * u * n ∈ Ω' := by rw [← e]; exact oN _ gn _ w o
  rw [sp g hg n hn o, sp (g * u) (H.mul_mem hg (hN hu)) n hn o', ← e]
  exact iN _ gn _ w
end grp

section top
variable {H : Subgroup G}

theorem dnsPt {I A : Type} {fr : I → G} {s : Set I} {f : G → A} (d : Dns H fr s) (hf : LcOn H f) {g : G}
    (hg : g ∈ H) : ∃ i ∈ s, f (fr i) = f g := by
  obtain ⟨N, fN, hN⟩ := hf
  have op : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (Gal N : Set G)) :=
    (isOpen_Gal N).preimage (continuous_const.mul continuous_id)
  obtain ⟨x, hx, i, hi, rfl⟩ := mem_closure_iff.1 (d.2 hg) _ op (by simpa using (Gal N).one_mem)
  have e : g * (g⁻¹ * fr i) = fr i := by group
  refine ⟨i, hi, ?_⟩
  have := hN g hg _ (H.mul_mem (H.inv_mem hg) (d.1 i hi)) hx
  rwa [e] at this

theorem lcPair {A B : Type} {f : G → A} {f' : G → B} (h : LcOn H f) (h' : LcOn H f') :
    LcOn H fun g => (f g, f' g) := by
  obtain ⟨N, fN, hN⟩ := h
  obtain ⟨M, fM, hM⟩ := h'
  refine ⟨N ⊔ M, inferInstance, fun g hg u hu hu' => ?_⟩
  rw [Gal_sup] at hu'
  exact Prod.ext (hN g hg u hu hu'.1) (hM g hg u hu hu'.2)

theorem lcPi {ι A : Type} [Finite ι] {f : ι → G → A} (h : ∀ j, LcOn H (f j)) :
    LcOn H fun g j => f j g := by
  choose N fN hN using h
  have : ∀ j, FiniteDimensional ℚ (N j) := fN
  exact ⟨⨆ j, N j, inferInstance,
    fun g hg u hu hu' => funext fun j => hN j g hg u hu (Gal_anti (le_iSup N j) hu')⟩

theorem lcMap {A B : Type} {f : G → A} (h : LcOn H f) (p : A → B) : LcOn H fun g => p (f g) := by
  obtain ⟨N, fN, hN⟩ := h
  exact ⟨N, fN, fun g hg u hu hu' => congrArg p (hN g hg u hu hu')⟩

theorem lcNorm {A : Type} {f : G → A} (h : LcOn H f) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    (∀ g : G, ∀ n ∈ Gal N, g * n * g⁻¹ ∈ Gal N) ∧ ∀ g ∈ H, ∀ u ∈ H, u ∈ Gal N → f (g * u) = f g := by
  obtain ⟨N, fN, hN⟩ := h
  obtain ⟨M, fM, le, nr⟩ := exists_normal N
  exact ⟨M, fM, nr, fun g hg u hu hu' => hN g hg u hu (Gal_anti le hu')⟩
end top

section alg
variable {A : Type} [CommRing A]

def systemDeterminant (p p' q q' : Aˣ) : A := ((p * q' : Aˣ) : A) - ((q * p' : Aˣ) : A)
def solv (p p' q q' : Aˣ) (u v : A) : A × A :=
  (Ring.inverse (systemDeterminant p p' q q') * (q' * u - p' * v), Ring.inverse (systemDeterminant p p' q q') * (p * v - q * u))

theorem solvEq {p p' q q' : Aˣ} {u v x y : A} (h : IsUnit (systemDeterminant p p' q q')) (hu : u = p * x + p' * y)
    (hv : v = q * x + q' * y) : solv p p' q q' u v = (x, y) := by
  have e1 : (q' : A) * u - p' * v = systemDeterminant p p' q q' * x := by
    subst hu hv; simp only [systemDeterminant, Units.val_mul]; ring
  have e2 : (p : A) * v - q * u = systemDeterminant p p' q q' * y := by
    subst hu hv; simp only [systemDeterminant, Units.val_mul]; ring
  simp only [solv, e1, e2, ← mul_assoc, Ring.inverse_mul_cancel _ h, one_mul]

def solvableLocus (θ θ' : Fin 4 → G → Aˣ) (i j : Fin 4) : Set G := {g | IsUnit (systemDeterminant (θ i g) (θ' i g) (θ j g) (θ' j g))}
def rowPairSolution (θ θ' : Fin 4 → G → Aˣ) (t : Fin 4 → G → A) (i j : Fin 4) (g : G) : A × A :=
  solv (θ i g) (θ' i g) (θ j g) (θ' j g) (t i g) (t j g)

variable {H N : Subgroup G} {θ θ' : Fin 4 → G → Aˣ} {t : Fin 4 → G → A} {i j : Fin 4}

theorem systemSolution_eq {g : G} {x y : A} (o : g ∈ solvableLocus θ θ' i j) (hi : t i g = θ i g * x + θ' i g * y)
    (hj : t j g = θ j g * x + θ' j g * y) : rowPairSolution θ θ' t i j g = (x, y) := solvEq o hi hj

theorem solvableLocus_invariant (hi : IsRightInvariantOn H N (θ i) ∧ IsRightInvariantOn H N (θ' i) ∧ IsRightInvariantOn H N (t i))
    (hj : IsRightInvariantOn H N (θ j) ∧ IsRightInvariantOn H N (θ' j) ∧ IsRightInvariantOn H N (t j)) :
    ∀ g ∈ H, ∀ n ∈ N, g ∈ solvableLocus θ θ' i j → g * n ∈ solvableLocus θ θ' i j := by
  intro g hg n hn o
  change IsUnit (systemDeterminant _ _ _ _)
  rw [hi.1 g hg n hn, hi.2.1 g hg n hn, hj.1 g hg n hn, hj.2.1 g hg n hn]
  exact o

theorem systemSolution_invariant (hi : IsRightInvariantOn H N (θ i) ∧ IsRightInvariantOn H N (θ' i) ∧ IsRightInvariantOn H N (t i))
    (hj : IsRightInvariantOn H N (θ j) ∧ IsRightInvariantOn H N (θ' j) ∧ IsRightInvariantOn H N (t j)) :
    ∀ g ∈ H, ∀ n ∈ N, rowPairSolution θ θ' t i j (g * n) = rowPairSolution θ θ' t i j g := by
  intro g hg n hn
  simp only [rowPairSolution]
  rw [hi.1 g hg n hn, hi.2.1 g hg n hn, hi.2.2 g hg n hn, hj.1 g hg n hn, hj.2.1 g hg n hn, hj.2.2 g hg n hn]

theorem lc3 {I : Type} {fr : I → G} {a b : I → A} {s : Set I} {ϑ ϑ' : G → Aˣ} {τ : G → A}
    (R : T.Run H fr a b s ϑ ϑ' τ) : LcOn H fun g => (ϑ g, ϑ' g, τ g) :=
  lcPair R.lθ (lcPair R.lθ' R.lt)

theorem runAt {I : Type} {fr : I → G} {a b : I → A} {s : Set I} {ϑ ϑ' : G → Aˣ} {τ : G → A}
    (R : T.Run H fr a b s ϑ ϑ' τ) {x : I} (hx : x ∈ s) {g : G}
    (e : (ϑ (fr x), ϑ' (fr x), τ (fr x)) = (ϑ g, ϑ' g, τ g)) : τ g = ϑ g * a x + ϑ' g * b x := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  rw [← e1, ← e2, ← e3]
  exact R.eq x hx
end alg
end LocallyConstantGluing₂
end LocalGlobalTorsion
end
end
section

open scoped Matrix

namespace LocalGlobalTorsion.T
namespace MonoidAlgebraMatrixRelations
variable {R : Type} [CommRing R]

theorem tri_step {n : ℕ} {B A : Matrix (Fin n) (Fin n) R} {m : Fin n}
    (hB : ∀ a, ∀ b : Fin n, b < m → B a b = 0) (hA : A.BlockTriangular id) (hm : A m m = 0) :
    ∀ a, ∀ b : Fin n, b ≤ m → (B * A) a b = 0 := by
  intro a b hb
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : c < m
  · rw [hB a c h1, zero_mul]
  · by_cases h2 : b < c
    · rw [hA (show id b < id c from h2), mul_zero]
    · have e1 : c = m := le_antisymm ((not_lt.1 h2).trans hb) (not_lt.1 h1)
      have e2 : b = m := le_antisymm hb ((not_lt.1 h1).trans (not_lt.1 h2))
      rw [e1, e2, hm, mul_zero]

theorem prod_four_triangular_eq_zero {A0 A1 A2 A3 : Matrix (Fin 4) (Fin 4) R} (t0 : A0.BlockTriangular id)
    (t1 : A1.BlockTriangular id) (t2 : A2.BlockTriangular id) (t3 : A3.BlockTriangular id)
    (z0 : A0 0 0 = 0) (z1 : A1 1 1 = 0) (z2 : A2 2 2 = 0) (z3 : A3 3 3 = 0) :
    A0 * A1 * A2 * A3 = 0 := by
  have h0 := tri_step (B := 1) (m := 0) (fun a b h => absurd h (Fin.not_lt_zero b)) t0 z0
  have h1 := tri_step (m := 1) (fun a b h => h0 a b (by omega)) t1 z1
  have h2 := tri_step (m := 2) (fun a b h => h1 a b (by omega)) t2 z2
  have h3 := tri_step (m := 3) (fun a b h => h2 a b (by omega)) t3 z3
  rw [one_mul] at h3
  ext a b
  exact h3 a b (by omega)

theorem tri_sub {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (h : M.BlockTriangular id) (c : R) :
    (M - c • (1 : Matrix (Fin n) (Fin n) R)).BlockTriangular id := by
  intro i j hij
  have : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
  simp [Matrix.sub_apply, h hij, this]

theorem pow_tri {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (h : M.BlockTriangular id) (m : ℕ) :
    (M ^ m).BlockTriangular id ∧ ∀ i, (M ^ m) i i = M i i ^ m := by
  induction m with
  | zero => exact ⟨by simpa using Matrix.blockTriangular_one, fun i => by simp⟩
  | succ m ih =>
    refine ⟨by rw [pow_succ]; exact ih.1.mul h, fun i => ?_⟩
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih.2, pow_succ]
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with e | e
      · rw [ih.1 (show id c < id i from e), zero_mul]
      · rw [h (show id i < id c from e), mul_zero]
    · simp

theorem tr_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (h : M.BlockTriangular id) (m : ℕ) :
    (M ^ m).trace = ∑ i, M i i ^ m := by
  simp [Matrix.trace, (pow_tri h m).2]

theorem split2 (F : Matrix (Fin 2) (Fin 2) R) (b0 b1 : R) (hδ : IsUnit (b0 - b1))
    (h : (F - b0 • 1) * (F - b1 • 1) = 0) (hD : IsUnit (F.trace ^ 2 - 4 * F.det)) :
    ∃ e : Matrix (Fin 2) (Fin 2) R, e * e = e ∧ e.trace = 1 ∧ F = b0 • e + b1 • (1 - e) ∧
      (∀ Y : Matrix (Fin 2) (Fin 2) R, Y * F = F * Y → Y * e = e * Y) ∧
      ∀ (Y : Matrix (Fin 2) (Fin 2) R) (x0 x1 : R), Y * F = F * Y → (Y - x0 • 1) * (F - b1 • 1) = 0 →
        (F - b0 • 1) * (Y - x1 • 1) = 0 → Y = x0 • e + x1 • (1 - e) := by
  obtain ⟨d, hd⟩ := hδ.exists_right_inv
  set W := F - b1 • (1 : Matrix (Fin 2) (Fin 2) R) with hW
  set V := F - b0 • (1 : Matrix (Fin 2) (Fin 2) R) with hV
  have WV : W = V + (b0 - b1) • 1 := by rw [hW, hV, sub_smul]; abel
  have FW : F = W + b1 • 1 := by rw [hW]; abel
  have WW : W * W = (b0 - b1) • W := by
    conv_lhs => lhs; rw [WV]
    rw [add_mul, h, zero_add, Matrix.smul_mul, one_mul]
  have tr : F.trace = b0 + b1 := by
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e11 := congrFun (congrFun h 1) 1
    simp [hW, hV, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply] at e00 e01 e11
    obtain ⟨D', hD'⟩ := hD.exists_right_inv
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hD'
    rw [Matrix.trace_fin_two]
    have s0 : (F 0 0 + F 1 1 - b0 - b1) * ((F 0 0 + F 1 1) ^ 2 - 4 * (F 0 0 * F 1 1 - F 0 1 * F 1 0)) = 0 := by
      linear_combination (F 0 0 - F 1 1) * (e00 - e11) + 4 * F 1 0 * e01
    have : F 0 0 + F 1 1 - b0 - b1 = 0 := by
      linear_combination D' * s0 - (F 0 0 + F 1 1 - b0 - b1) * hD'
    linear_combination this
  have trW : W.trace = b0 - b1 := by
    rw [hW, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, tr]
    simp
    ring
  refine ⟨d • W, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, WW, smul_smul, smul_smul]
    congr 1
    linear_combination d * hd
  · rw [Matrix.trace_smul, trW, smul_eq_mul]
    linear_combination hd
  · have : b0 • d • W + b1 • (1 - d • W) = ((b0 - b1) * d) • W + b1 • 1 := by
      module
    rw [this, hd, one_smul]
    exact FW
  · intro Y hY
    have : Y * W = W * Y := by
      rw [hW, mul_sub, sub_mul, hY]; simp
    rw [Matrix.mul_smul, Matrix.smul_mul, this]
  · intro Y x0 x1 hY h1 h2
    have c : Y * W = W * Y := by
      rw [hW, mul_sub, sub_mul, hY]; simp
    have c' : Y * V = V * Y := by
      rw [hV, mul_sub, sub_mul, hY]; simp
    have YW : Y * W = x0 • W := by
      rw [sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] at h1; exact h1
    have VY : V * Y = x1 • V := by
      rw [mul_sub, Matrix.mul_smul, mul_one, sub_eq_zero] at h2; exact h2
    have oe : 1 - d • W = -(d • V) := by
      rw [WV, smul_add, smul_smul, mul_comm, hd, one_smul]; abel
    have e1 : Y = Y * (d • W) + Y * (1 - d • W) := by rw [← mul_add]; simp
    rw [oe] at e1 ⊢
    have a1 : Y * (d • W) = x0 • d • W := by rw [Matrix.mul_smul, YW, smul_comm]
    have a2 : Y * -(d • V) = x1 • -(d • V) := by
      rw [mul_neg, Matrix.mul_smul, c', VY, smul_neg, smul_comm]
    rw [a1, a2] at e1
    exact e1

end MonoidAlgebraMatrixRelations
end LocalGlobalTorsion.T
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.T
namespace MonoidAlgebraMatrixRelations
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def homMat {n : ℕ} {S : Type} [CommRing S] {H : Subgroup G} (ρ : Rep n S) (h : IsHom H ρ) :
    H →* Matrix (Fin n) (Fin n) S where
  toFun g := (ρ g).val
  map_one' := by simp [AutomorphyLiftingStatement.IsHom.one h]
  map_mul' a b := by simp [h _ a.2 _ b.2]

def liftM {n : ℕ} {A S : Type} [CommRing A] [CommRing S] {H : Subgroup G} (ε : A →+* S) (ρ : Rep n S)
    (h : IsHom H ρ) : MonoidAlgebra A H →+* Matrix (Fin n) (Fin n) S :=
  MonoidAlgebra.liftNCRingHom ((Matrix.scalar (Fin n)).comp ε) (homMat ρ h)
    fun _ _ => Matrix.scalar_commute _ (fun _ => Commute.all _ _) _

section
variable {n : ℕ} {A S : Type} [CommRing A] [CommRing S] {H : Subgroup G} (ε : A →+* S) (ρ : Rep n S)
    (h : IsHom H ρ)

theorem liftM_single (g : H) (Q : A) : liftM ε ρ h (MonoidAlgebra.single g Q) = ε Q • (ρ g).val := by
  simp [liftM, homMat, Matrix.smul_eq_diagonal_mul, Matrix.scalar_apply]

theorem liftM_of (g : H) : liftM ε ρ h (MonoidAlgebra.single g 1) = (ρ g).val := by
  simp [liftM_single]

theorem liftM_sc (Q : A) : liftM ε ρ h (MonoidAlgebra.single 1 Q) = ε Q • 1 := by
  simp [liftM_single, AutomorphyLiftingStatement.IsHom.one h]

theorem liftM_eq (z : MonoidAlgebra A H) : liftM ε ρ h z = z.coeff.sum fun g Q => ε Q • (ρ g).val := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single z]
  rw [map_finsuppSum]
  exact Finset.sum_congr rfl fun g _ => liftM_single ε ρ h g _
end

def coefficientRingInclusion (E : Cf l) : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right

def evalPt {Y : Type} (E : Cf l) (w : Y → Ol l) : MvPolynomial Y (OE E) →+* Ol l :=
  MvPolynomial.eval₂Hom (coefficientRingInclusion E) w
def mvPolynomialEvalCNL {Y : Type} (T : CompleteNoetherianLocalAlgebra E) (y : Y → T.R) : MvPolynomial Y (OE E) →+* T.R :=
  MvPolynomial.eval₂Hom (algebraMap (OE E) T.R) y

theorem fam_ext {k : Fld} {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} {X J : Type} {x : X → T.R} {t : G → T.R}
    {r : J → Rep n (Ol l)} {val : J → X → Ol l} (h : Fam (Gal k) T n x t r val) :
    Fam (Gal k) T n (Sum.elim x fun g : Gal k => t g) t r
      (fun j => Sum.elim (val j) fun g : Gal k => (r j g).val.trace) where
  fin := h.fin
  rep := h.rep
  clo := by
    intro B _ u v hc Q hQ
    let f : (X ⊕ Gal k) ⊕ Gal k → X ⊕ Gal k := Sum.elim id Sum.inr
    have := h.clo B u v hc (MvPolynomial.rename f Q) (fun j => by
      rw [MvPolynomial.eval_rename]
      convert hQ j using 3
      funext a
      rcases a with (a | a) | a <;> rfl)
    rw [MvPolynomial.eval₂_rename] at this
    convert this using 2
    funext a
    rcases a with (a | a) | a <;> rfl
  mx := by
    rintro j (a | g)
    · exact h.mx j a
    · exact h.mt j g g.2
  mt := h.mt
  lc := h.lc

theorem liftM_eq_zero_of_forall_point {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {a n : ℕ} {Y J : Type} {y : Y → T.R}
    {r : J → Rep n (Ol l)} {val : J → Y → Ol l} {ρ : Rep a T.R} (fd : FiniteDimensional ℚ_[l] E)
    (hr : ∀ j, IsHom H (r j)) (hρ : IsHom H ρ) (hq : Quo H T y r val ρ)
    (z : MonoidAlgebra (MvPolynomial Y (OE E)) H)
    (hz : ∀ j, liftM (evalPt E (val j)) (r j) (hr j) z = 0) : liftM (mvPolynomialEvalCNL T y) ρ hρ z = 0 := by
  classical
  obtain ⟨B, _, u, v, hc, hv⟩ := exists_inj T fd
  have sm : ∀ {M : Type} [AddCommMonoid M] (f : G → MvPolynomial Y (Ol l) → M), (∀ g, f g 0 = 0) →
      (((z.coeff.mapDomain Subtype.val).mapRange (MvPolynomial.map (coefficientRingInclusion E)) (map_zero _)).sum f) =
        z.coeff.sum fun g Q => f g (MvPolynomial.map (coefficientRingInclusion E) Q) := fun f h0 => by
    rw [Finsupp.sum_mapRange_index h0, Finsupp.sum_mapDomain_index_inj Subtype.val_injective]
  have key := hq B u v hc ((z.coeff.mapDomain Subtype.val).mapRange (MvPolynomial.map (coefficientRingInclusion E)) (map_zero _))
    (fun g hg => by
      have h1 := Finsupp.support_mapRange hg
      have h2 := Finsupp.mapDomain_support h1
      obtain ⟨g', -, rfl⟩ := Finset.mem_image.1 h2
      exact g'.2)
    (fun j => by
      rw [sm _ (fun g => by simp)]
      have := hz j
      rw [liftM_eq] at this
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun g _ => ?_
      beta_reduce
      rw [MvPolynomial.eval_map]
      rfl)
  rw [sm _ (fun g => by simp)] at key
  have cmp : u.comp (coefficientRingInclusion E) = v.comp (algebraMap _ T.R) := RingHom.ext fun o => hc o
  have e : ∀ Q : MvPolynomial Y (OE E), MvPolynomial.eval₂ u (fun a => v (y a)) (MvPolynomial.map (coefficientRingInclusion E) Q) =
      v (mvPolynomialEvalCNL T y Q) := fun Q => by
    rw [MvPolynomial.eval₂_map, cmp]
    exact (MvPolynomial.eval₂_comp_left v _ y Q).symm
  rw [liftM_eq]
  ext i j
  apply hv
  have := congrFun (congrFun key i) j
  simp only [e, Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.zero_apply] at this
  simpa [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, map_sum] using this

end MonoidAlgebraMatrixRelations
end LocalGlobalTorsion.T
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.T
namespace MonoidAlgebraMatrixRelations
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem isUnit_of_residueMap_ne_zero (T : CompleteNoetherianLocalAlgebra E) {x : T.R} (h : rr T x ≠ 0) : IsUnit x := by
  by_contra hx
  have h1 : x ∈ maximalIdeal T.R := hx
  rw [← ker_residueMap, RingHom.mem_ker] at h1
  exact h h1

theorem finish_T (T : CompleteNoetherianLocalAlgebra E) (F : Matrix (Fin 2) (Fin 2) T.R) (b : Fin 4 → T.R) (α : Fin 4 → OE E)
    (hα : Function.Injective fun i => rs E (α i)) (hb : ∀ i, rr T (b i) = rs E (α i))
    (htr : F.trace - algebraMap _ T.R (α 0 + α 1) ∈ maximalIdeal T.R)
    (hdet : F.det - algebraMap _ T.R (α 0 * α 1) ∈ maximalIdeal T.R)
    (h : (F - b 0 • 1) * (F - b 1 • 1) * (F - b 2 • 1) * (F - b 3 • 1) = 0) :
    ∃ e : Matrix (Fin 2) (Fin 2) T.R, e * e = e ∧ e.trace = 1 ∧
      (∀ Y : Matrix (Fin 2) (Fin 2) T.R, Y * F = F * Y → Y * e = e * Y) ∧
      (∀ (Y : Matrix (Fin 2) (Fin 2) T.R) (x0 x1 : T.R), Y * F = F * Y →
        (Y - x0 • 1) * (F - b 1 • 1) * (F - b 2 • 1) * (F - b 3 • 1) = 0 →
        (F - b 0 • 1) * (Y - x1 • 1) * (F - b 2 • 1) * (F - b 3 • 1) = 0 → Y = x0 • e + x1 • (1 - e)) ∧
      ∀ i j, (F - (algebraMap _ T.R (α 0) • e + algebraMap _ T.R (α 1) • (1 - e))) i j ∈ maximalIdeal T.R := by
  have rt : rr T F.trace = rs E (α 0) + rs E (α 1) := by
    rw [← map_add, ← (residueMap_eq_iff_sub_mem_maximalIdeal T).2 htr]
  have rd : rr T F.det = rs E (α 0) * rs E (α 1) := by
    rw [← map_mul, ← (residueMap_eq_iff_sub_mem_maximalIdeal T).2 hdet]
  have ne : ∀ a c : Fin 4, a ≠ c → rs E (α a) - rs E (α c) ≠ 0 := fun a c e => sub_ne_zero.2 (hα.ne e)
  have ud : ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → IsUnit (F - b i • (1 : Matrix (Fin 2) (Fin 2) T.R)) := fun i h0 h1 => by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_of_residueMap_ne_zero T
    have : (F - b i • (1 : Matrix (Fin 2) (Fin 2) T.R)).det = b i ^ 2 - F.trace * b i + F.det := by
      simp [Matrix.det_fin_two, Matrix.trace_fin_two]
      ring
    rw [this]
    simp only [map_add, map_sub, map_mul, map_pow, rt, rd, hb]
    have e : rs E (α i) ^ 2 - (rs E (α 0) + rs E (α 1)) * rs E (α i) + rs E (α 0) * rs E (α 1) =
        (rs E (α i) - rs E (α 0)) * (rs E (α i) - rs E (α 1)) := by ring
    rw [e]
    exact mul_ne_zero (ne _ _ h0) (ne _ _ h1)
  obtain ⟨V2, hV2⟩ := (ud 2 (by decide) (by decide)).exists_right_inv
  obtain ⟨V3, hV3⟩ := (ud 3 (by decide) (by decide)).exists_right_inv
  have cn : ∀ Z : Matrix (Fin 2) (Fin 2) T.R, Z * (F - b 2 • 1) * (F - b 3 • 1) = 0 → Z = 0 := fun Z hZ => by
    calc Z = Z * (F - b 2 • 1) * (F - b 3 • 1) * (V3 * V2) := by
          rw [mul_assoc (Z * _), ← mul_assoc (F - b 3 • 1), hV3, one_mul, mul_assoc, hV2, mul_one]
      _ = 0 := by rw [hZ, zero_mul]
  have hD : IsUnit (F.trace ^ 2 - 4 * F.det) := by
    apply isUnit_of_residueMap_ne_zero T
    simp only [map_sub, map_mul, map_pow, rt, rd, map_ofNat]
    have e : (rs E (α 0) + rs E (α 1)) ^ 2 - 4 * (rs E (α 0) * rs E (α 1)) = (rs E (α 0) - rs E (α 1)) ^ 2 := by ring
    rw [e]
    exact pow_ne_zero _ (ne _ _ (by decide))
  have hδ : IsUnit (b 0 - b 1) := by
    apply isUnit_of_residueMap_ne_zero T
    rw [map_sub, hb, hb]
    exact ne _ _ (by decide)
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := split2 F (b 0) (b 1) hδ (cn _ h) hD
  refine ⟨e, e1, e2, e4, fun Y x0 x1 hY h1 h2 => e5 Y x0 x1 hY (cn _ h1) (cn _ h2), fun i j => ?_⟩
  have m0 := (residueMap_eq_iff_sub_mem_maximalIdeal T).1 (hb 0)
  have m1 := (residueMap_eq_iff_sub_mem_maximalIdeal T).1 (hb 1)
  have : F - (algebraMap _ T.R (α 0) • e + algebraMap _ T.R (α 1) • (1 - e)) =
      (b 0 - algebraMap _ T.R (α 0)) • e + (b 1 - algebraMap _ T.R (α 1)) • (1 - e) := by
    conv_lhs => rw [e3]
    module
  rw [this, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ m0) (Ideal.mul_mem_right _ _ m1)

end MonoidAlgebraMatrixRelations
end LocalGlobalTorsion.T
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing
open AutomorphyLiftingStatement
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {A : Type} [CommRing A] {n : ℕ} {H : Subgroup G}

def monoidAlgebraLinearExtension (ρ : Rep n A) : MonoidAlgebra A G →+ Matrix (Fin n) (Fin n) A :=
  (Finsupp.liftAddHom fun g => (smulAddHom A (Matrix (Fin n) (Fin n) A)).flip (ρ g).val).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem monoidAlgebraLinearExtension_apply (ρ : Rep n A) (y : MonoidAlgebra A G) :
    monoidAlgebraLinearExtension ρ y = y.coeff.sum fun g c => c • (ρ g).val := by
  simp only [monoidAlgebraLinearExtension, AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.liftAddHom_apply]; rfl

theorem monoidAlgebraLinearExtension_single (ρ : Rep n A) (g : G) (c : A) : monoidAlgebraLinearExtension ρ (MonoidAlgebra.single g c) = c • (ρ g).val := by
  rw [monoidAlgebraLinearExtension_apply, MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_smul _ _)

def IsSupportedInSubgroup (H : Subgroup G) (y : MonoidAlgebra A G) : Prop := ∀ g ∈ y.coeff.support, g ∈ H

theorem isSupportedInSubgroup_mul {y z : MonoidAlgebra A G} (hy : IsSupportedInSubgroup H y) (hz : IsSupportedInSubgroup H z) : IsSupportedInSubgroup H (y * z) := by
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset y z hg)
  exact H.mul_mem (hy a ha) (hz b hb)

theorem isSupportedInSubgroup_one : IsSupportedInSubgroup H (1 : MonoidAlgebra A G) := by
  intro g hg
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hg
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg)]; exact H.one_mem

theorem isSupportedInSubgroup_pow {y : MonoidAlgebra A G} (hy : IsSupportedInSubgroup H y) : ∀ k : ℕ, IsSupportedInSubgroup H (y ^ k)
  | 0 => by rw [pow_zero]; exact isSupportedInSubgroup_one
  | k + 1 => by rw [pow_succ]; exact isSupportedInSubgroup_mul (isSupportedInSubgroup_pow hy k) hy

theorem hom_one' {ρ : Rep n A} (h : IsHom H ρ) : ρ 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem monoidAlgebraLinearExtension_mul {ρ : Rep n A} (hρ : IsHom H ρ) {y z : MonoidAlgebra A G} (hy : IsSupportedInSubgroup H y) (hz : IsSupportedInSubgroup H z) :
    monoidAlgebraLinearExtension ρ (y * z) = monoidAlgebraLinearExtension ρ y * monoidAlgebraLinearExtension ρ z := by
  rw [MonoidAlgebra.mul_def, map_finsuppSum, monoidAlgebraLinearExtension_apply, monoidAlgebraLinearExtension_apply, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun b hb => ?_
  rw [monoidAlgebraLinearExtension_single, hρ a (hy a ha) b (hz b hb), Units.val_mul, smul_mul_smul_comm]

theorem monoidAlgebraLinearExtension_one {ρ : Rep n A} (hρ : IsHom H ρ) : monoidAlgebraLinearExtension ρ 1 = 1 := by
  rw [MonoidAlgebra.one_def, monoidAlgebraLinearExtension_single, hom_one' hρ, one_smul, Units.val_one]

theorem monoidAlgebraLinearExtension_pow {ρ : Rep n A} (hρ : IsHom H ρ) {y : MonoidAlgebra A G} (hy : IsSupportedInSubgroup H y) :
    ∀ k : ℕ, monoidAlgebraLinearExtension ρ (y ^ k) = monoidAlgebraLinearExtension ρ y ^ k
  | 0 => by rw [pow_zero, pow_zero, monoidAlgebraLinearExtension_one hρ]
  | k + 1 => by rw [pow_succ, pow_succ, monoidAlgebraLinearExtension_mul hρ (isSupportedInSubgroup_pow hy k) hy, monoidAlgebraLinearExtension_pow hρ hy k]

theorem trace_monoidAlgebraLinearExtension (ρ : Rep n A) (y : MonoidAlgebra A G) :
    (monoidAlgebraLinearExtension ρ y).trace = y.coeff.sum fun g c => c * (ρ g).val.trace := by
  rw [monoidAlgebraLinearExtension_apply, Finsupp.sum, Matrix.trace_sum, Finsupp.sum]
  simp only [Matrix.trace_smul, smul_eq_mul]

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions

namespace LocalGlobalTorsion
namespace T
open LocallyConstantGluing₂

theorem sep_holds₂ : Sep := by
  intro k A I _ fr a b s θ θ' t N' N'' _ l1 l2 n1 n2 R D i1 i2 u1 u2
  have A0 := i1 0 (by decide)
  have A1 := i1 1 (by decide)
  have B2 := i2 2 (by decide)
  have B3 := i2 3 (by decide)
  have L := lcPi (fun j => lc3 (R j))
  have eqn : ∀ {x : I} {g : G}, x ∈ ⋂ i, s i →
      (fun j => (θ j (fr x), θ' j (fr x), t j (fr x))) = (fun j => (θ j g, θ' j g, t j g)) →
      ∀ j, t j g = θ j g * a x + θ' j g * b x :=
    fun hx e j => runAt (R j) (Set.mem_iInter.1 hx j) (congrFun e j)
  have ag : ∀ g ∈ Gal k, g ∈ solvableLocus θ θ' 0 1 → g ∈ solvableLocus θ θ' 2 3 →
      rowPairSolution θ θ' t 0 1 g = rowPairSolution θ θ' t 2 3 g := by
    intro g hg o1 o2
    obtain ⟨x, hx, e⟩ := dnsPt D L hg
    have q := eqn hx e
    rw [systemSolution_eq o1 (q 0) (q 1), systemSolution_eq o2 (q 2) (q 3)]
  have W := glue (Gal k) N' N'' (solvableLocus θ θ' 0 1) (solvableLocus θ θ' 2 3) (rowPairSolution θ θ' t 0 1) (rowPairSolution θ θ' t 2 3) l1 l2 n1
    (solvableLocus_invariant A0 A1) (solvableLocus_invariant B2 B3) (systemSolution_invariant A0 A1) (systemSolution_invariant B2 B3) ag u2
  obtain ⟨c₀, sp⟩ := exists_extension_by_translation _ _ _ _ l1 W
  have iv : ∀ N ≤ Gal k, (∀ g ∈ Gal k, ∀ n ∈ N, g * n * g⁻¹ ∈ N) →
      (∀ i, IsRightInvariantOn (Gal k) N (θ i) ∧ IsRightInvariantOn (Gal k) N (θ' i) ∧ IsRightInvariantOn (Gal k) N (t i)) →
      ∀ g ∈ Gal k, ∀ u ∈ N, c₀ (g * u) = c₀ g := fun N hN nr hi =>
    extension_invariant (Gal k) N' N _ _ c₀ l1 sp u1 hN nr (solvableLocus_invariant (hi 0) (hi 1)) (systemSolution_invariant (hi 0) (hi 1))
  have lc : LcOn (Gal k) c₀ := by
    obtain ⟨M, fM, nr, hM⟩ := lcNorm L
    refine ⟨M, fM, fun g hg u hu hu' => iv (Gal k ⊓ Gal M) inf_le_left ?_ ?_ g hg u ⟨hu, hu'⟩⟩
    · intro g hg n hn
      exact ⟨(Gal k).mul_mem ((Gal k).mul_mem hg hn.1) ((Gal k).inv_mem hg), nr g n hn.2⟩
    · intro i
      have q : ∀ g ∈ Gal k, ∀ n ∈ Gal k ⊓ Gal M,
          (θ i (g * n), θ' i (g * n), t i (g * n)) = (θ i g, θ' i g, t i g) :=
        fun g hg n hn => congrFun (hM g hg n hn.1 hn.2) i
      exact ⟨fun g hg n hn => congrArg (fun z => z.1) (q g hg n hn),
        fun g hg n hn => congrArg (fun z => z.2.1) (q g hg n hn),
        fun g hg n hn => congrArg (fun z => z.2.2) (q g hg n hn)⟩
  refine ⟨fun g => (c₀ g).1, fun g => (c₀ g).2, lcMap lc Prod.fst, lcMap lc Prod.snd, ?_, ?_⟩
  · intro N hN nr hi
    exact ⟨fun g hg n hn => congrArg Prod.fst (iv N hN nr hi g hg n hn),
      fun g hg n hn => congrArg Prod.snd (iv N hN nr hi g hg n hn)⟩
  · intro s₅ θ₅ θ₅' t₅ R5 D5 v1 v2 v3 g hg
    obtain ⟨n, hn, o⟩ := u1 g hg
    have hh := (Gal k).mul_mem hg (l1 hn)
    obtain ⟨x, ⟨h5, hs⟩, e⟩ := dnsPt D5 (lcPair L (lc3 R5)) hh
    have e' := Prod.mk.inj e
    have q := eqn hs e'.1
    have c : rowPairSolution θ θ' t 0 1 (g * n) = (a x, b x) := systemSolution_eq o (q 0) (q 1)
    have r := runAt R5 h5 e'.2
    rw [v1 g hg n hn, v2 g hg n hn, v3 g hg n hn] at r
    show t₅ g = θ₅ g * (c₀ g).1 + θ₅' g * (c₀ g).2
    rw [sp g hg n hn o, c]
    exact r
end T
end LocalGlobalTorsion

end
section

open Matrix

namespace LocalGlobalTorsion.T.QuotientInclusionSum
variable {k : Type} [Field k] {a : ℕ}

abbrev SquareMatrix (k : Type) (a : ℕ) : Type := Matrix (Fin a) (Fin a) k

theorem full_of (W : Submodule k (SquareMatrix k a × SquareMatrix k a)) (hm : ∀ p ∈ W, ∀ q ∈ W, p * q ∈ W)
    (s₁ : ∀ x, ∃ y, (x, y) ∈ W) (s₂ : ∀ y, ∃ x, (x, y) ∈ W) {x : SquareMatrix k a}
    (hx : (x, (0 : SquareMatrix k a)) ∈ W) (h0 : x ≠ 0) : W = ⊤ := by
  obtain ⟨p, q, hc⟩ : ∃ p q, x p q ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (Matrix.ext h)
  have h1 : ∀ i j, (single i j (x p q), (0 : SquareMatrix k a)) ∈ W := fun i j => by
    obtain ⟨y₁, h₁⟩ := s₁ (single i p 1)
    obtain ⟨y₂, h₂⟩ := s₁ (single q j 1)
    have := hm _ (hm _ h₁ _ hx) _ h₂
    simpa [Matrix.single_mul_mul_single] using this
  have h2 : ∀ m : SquareMatrix k a, (m, (0 : SquareMatrix k a)) ∈ W := fun m => by
    let U : Submodule k (SquareMatrix k a) := W.comap (LinearMap.inl k _ _)
    have hU : m ∈ U := by
      rw [Matrix.matrix_eq_sum_single m]
      refine U.sum_mem fun i _ => U.sum_mem fun j _ => ?_
      have : single i j (m i j) = (m i j / x p q) • single i j (x p q) := by
        rw [Matrix.smul_single, smul_eq_mul, div_mul_cancel₀ _ hc]
      rw [this]
      exact U.smul_mem _ (h1 i j)
    exact hU
  refine eq_top_iff.2 fun ⟨m₁, m₂⟩ _ => ?_
  obtain ⟨z, hz⟩ := s₂ m₂
  simpa using W.add_mem (h2 (m₁ - z)) hz

theorem mul_single_eq (y : SquareMatrix k a) (j c : Fin a) :
    y * single j c (1 : k) = ∑ i, y i j • single i c (1 : k) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases h : c = q <;> simp [h]

theorem sum_single_one : ∑ j, single j j (1 : k) = (1 : SquareMatrix k a) := by
  ext p q
  by_cases h : p = q
  · subst h
    simp [Matrix.sum_apply, Matrix.single_apply]
  · rw [Matrix.sum_apply, Matrix.one_apply_ne h]
    simp only [Matrix.single_apply]
    exact Finset.sum_eq_zero fun x _ => if_neg fun e => h (e.1.symm.trans e.2)

theorem trace_of (W : Submodule k (SquareMatrix k a × SquareMatrix k a)) (hm : ∀ p ∈ W, ∀ q ∈ W, p * q ∈ W)
    (s₁ : ∀ x, ∃ y, (x, y) ∈ W) (s₂ : ∀ y, ∃ x, (x, y) ∈ W)
    (hz : ∀ x : SquareMatrix k a, (x, (0 : SquareMatrix k a)) ∈ W → x = 0) (i₀ : Fin a) {x y : SquareMatrix k a}
    (h : (x, y) ∈ W) : x.trace = y.trace := by
  choose F hF using fun j => s₂ (single j i₀ (1 : k))
  choose G hG using fun j => s₂ (single i₀ j (1 : k))
  have key : ∀ {x y : SquareMatrix k a}, (x, y) ∈ W → ∀ j, x * F j = ∑ i, y i j • F i := by
    intro x y h j
    have h1 := hm _ h _ (hF j)
    have h2 : (∑ i, y i j • F i, y * single j i₀ (1 : k)) ∈ W := by
      have e : ((∑ i, y i j • F i, y * single j i₀ (1 : k)) : SquareMatrix k a × SquareMatrix k a) =
          ∑ i, y i j • (F i, single i i₀ (1 : k)) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_sum, Prod.smul_snd]
          exact mul_single_eq y j i₀
      rw [e]
      exact W.sum_mem fun i _ => W.smul_mem _ (hF i)
    have := W.sub_mem h1 h2
    exact sub_eq_zero.1 (hz _ (by simpa using this))
  obtain ⟨i, p, q, hne⟩ : ∃ i p q, F i p q ≠ 0 := by
    by_contra hc
    push Not at hc
    have hF0 : ∀ i, F i = 0 := fun i => Matrix.ext (hc i)
    have h1 : ((0 : SquareMatrix k a), (1 : SquareMatrix k a)) ∈ W := by
      have e : ((0 : SquareMatrix k a), (1 : SquareMatrix k a)) =
          ∑ j, (F j, single j i₀ (1 : k)) * (G j, single i₀ j (1 : k)) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum, hF0]
        · simp [Prod.snd_sum, sum_single_one]
      rw [e]
      exact W.sum_mem fun j _ => hm _ (hF j) _ (hG j)
    obtain ⟨z, hz'⟩ := s₁ 1
    have h2 := hm _ hz' _ h1
    have h3 := W.sub_mem hz' (by simpa using h2 : ((0 : SquareMatrix k a), z) ∈ W)
    have h4 : (1 : SquareMatrix k a) = 0 := hz _ (by simpa using h3)
    have := congrFun (congrFun h4 i₀) i₀
    simp at this
  let X : SquareMatrix k a := Matrix.of fun r j => F j r q
  have hX : ∀ {x y : SquareMatrix k a}, (x, y) ∈ W → x * X = X * y := by
    intro x y h
    ext r j
    have := congrFun (congrFun (key h j) r) q
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, X, Matrix.of_apply] at this ⊢
    rw [this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdet : X.det ≠ 0 := by
    intro e
    obtain ⟨v, hv, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hv
    obtain ⟨x', h'⟩ := s₂ (single i r (1 : k))
    have h2 : ((X * single i r (1 : k)) *ᵥ v) p = X p i * v r := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq, ite_and]
    rw [← hX h', ← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_zero] at h2
    exact (mul_ne_zero hne hr) h2.symm
  have hu : IsUnit X.det := isUnit_iff_ne_zero.2 hdet
  calc x.trace = (x * X * X⁻¹).trace := by rw [mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
    _ = (X * y * X⁻¹).trace := by rw [hX h]
    _ = y.trace := by rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]

theorem goursat (W : Submodule k (SquareMatrix k a × SquareMatrix k a)) (hm : ∀ p ∈ W, ∀ q ∈ W, p * q ∈ W)
    (s₁ : ∀ x, ∃ y, (x, y) ∈ W) (s₂ : ∀ y, ∃ x, (x, y) ∈ W) {x y : SquareMatrix k a}
    (h : (x, y) ∈ W) (hne : x.trace ≠ y.trace) : W = ⊤ := by
  by_cases hz : ∀ x : SquareMatrix k a, (x, (0 : SquareMatrix k a)) ∈ W → x = 0
  · cases a with
    | zero => exact (hne (by simp [Matrix.trace])).elim
    | succ n => exact (hne (trace_of W hm s₁ s₂ hz 0 h)).elim
  · push Not at hz
    obtain ⟨x', h1, h2⟩ := hz
    exact full_of W hm s₁ s₂ h1 h2

end LocalGlobalTorsion.T.QuotientInclusionSum
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace LocalGlobalTorsion.T
namespace TracePowerSums
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem unit_nat (T : CompleteNoetherianLocalAlgebra E) {n : ℕ} (h : Nat.Coprime n l) : IsUnit (n : T.R) := by
  by_contra hn
  have h1 : (n : T.R) ∈ maximalIdeal T.R := hn
  have h2 : (l : T.R) ∈ maximalIdeal T.R := by
    have := T.lam (l : OE E) norm_natCast_coefficientRing_lt_one
    simpa using this
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  have e : (1 : T.R) = (a : T.R) * n + b * l := by
    exact_mod_cast congrArg (Int.cast : ℤ → T.R) hab.symm
  have h3 : (1 : T.R) ∈ maximalIdeal T.R := by
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal T.R).ne_top h3

theorem hpow {M : Type} [Monoid M] {H : Subgroup G} {r : G → M} (h : IsHom H r) {g : G} (hg : g ∈ H) (n : ℕ) :
    r (g ^ (n + 1)) = r g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ g, h _ (H.pow_mem hg _) _ hg, ih, ← pow_succ]

theorem psum {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {X J : Type} {x : X → T.R} {t : G → T.R} {r : J → Rep 4 (Ol l)}
    {val : J → X → Ol l} (F : Fam H T 4 x t r val) {B : Type} [CommRing B] (u : Ol l →+* B) (v : T.R →+* B)
    (c : Cmp T u v) (vi : Function.Injective v) {g : G} (hg : g ∈ H) (D : Fin 4 → X) (m : ℕ)
    (hn : ∀ j, (r j (g ^ (m + 1))).val.trace = ∑ i, val j (D i) ^ (m + 1)) :
    t (g ^ (m + 1)) = ∑ i, x (D i) ^ (m + 1) := by
  let gg : H := ⟨g ^ (m + 1), H.pow_mem hg _⟩
  let Q : MvPolynomial (X ⊕ H) (Ol l) :=
    MvPolynomial.X (Sum.inr gg) - ∑ i, MvPolynomial.X (Sum.inl (D i)) ^ (m + 1)
  have h := F.clo B u v c Q fun j => by
    simp only [Q, map_sub, map_sum, map_pow, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    rw [sub_eq_zero]
    exact hn j
  simp only [Q, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    Sum.elim_inl, Sum.elim_inr] at h
  apply vi
  rw [map_sum]
  simp only [map_pow]
  exact sub_eq_zero.1 h
end TracePowerSums

open TracePowerSums in
theorem ihOf_holds : IhOf := by
  intro l _ E k T X J x t r val ρ₁ ρ₂ g D S F Bk hg hc u0 _
  obtain ⟨_, fd, _, hl⟩ := S
  obtain ⟨B, _, u, v, c, vi⟩ := exists_inj T fd
  have lp : l.Prime := Fact.out
  have h2 : IsUnit (2 : T.R) := by
    simpa using unit_nat (n := 2) T ((Nat.coprime_primes Nat.prime_two lp).2 (by omega))
  have h3 : IsUnit (3 : T.R) := by
    simpa using unit_nat (n := 3) T ((Nat.coprime_primes Nat.prime_three lp).2 (by omega))
  have P : ∀ m : ℕ, m < 4 → ((ρ₁ g).val ^ (m + 1)).trace + ((ρ₂ g).val ^ (m + 1)).trace =
      ∑ i, x (D i) ^ (m + 1) := by
    intro m hm
    have e1 : (ρ₁ (g ^ (m + 1))).val = (ρ₁ g).val ^ (m + 1) := by rw [hpow Bk.h₁ hg m]; simp
    have e2 : (ρ₂ (g ^ (m + 1))).val = (ρ₂ g).val ^ (m + 1) := by rw [hpow Bk.h₂ hg m]; simp
    rw [← e1, ← e2, ← Bk.tr _ (pow_mem hg _)]
    refine psum F u v c vi hg D m fun j => ?_
    have e : (r j (g ^ (m + 1))).val = (r j g).val ^ (m + 1) := by rw [hpow (F.rep j).1 hg m]; simp
    rw [e]
    obtain ⟨a1, a2, a3, a4⟩ := trace_pow_four_of_charpoly_split _ _ (hc j)
    interval_cases m
    · simpa using a1
    · exact a2
    · exact a3
    · exact a4
  exact two_step (ρ₁ g).val (ρ₂ g).val (fun i => x (D i)) h2 h3 (by simpa using P 0 (by omega)) (P 1 (by omega))
    (P 2 (by omega)) (P 3 (by omega)) (u0 0 (by simp)) (u0 1 (by simp))

end LocalGlobalTorsion.T
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPolynomial

noncomputable section
namespace LocalGlobalTorsion.CoefficientExtensionFamily

section Alg
variable {O A S : Type} [CommRing O] [CommRing A] [Algebra O A]

theorem krull [IsNoetherianRing O] [IsLocalRing O] [Module.Finite O A] (ϖ : O) (hϖ : ¬ IsUnit ϖ)
    (a : S → A) (v : A) (h : ∀ n : ℕ, ∃ i y, v - a i = ϖ ^ n • y) :
    ∃ P : MvPolynomial S O, aeval a P = v := by
  let C : Submodule O A := Subalgebra.toSubmodule (aeval a : MvPolynomial S O →ₐ[O] A).range
  have hI : Ideal.span {ϖ} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  have key := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := A ⧸ C) (Ideal.span {ϖ}) hI
  have hv : C.mkQ v ∈ (⨅ i : ℕ, (Ideal.span {ϖ}) ^ i • ⊤ : Submodule O (A ⧸ C)) := by
    refine Submodule.mem_iInf _ |>.2 fun n => ?_
    obtain ⟨i, y, e⟩ := h n
    have ai : a i ∈ C := ⟨X i, by simp⟩
    have e0 : C.mkQ (a i) = 0 := by simpa using ai
    have : C.mkQ v = ϖ ^ n • C.mkQ y := by
      rw [← map_smul, ← e, map_sub, e0, sub_zero]
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self ϖ) n) trivial
  rw [key, Submodule.mem_bot] at hv
  have : v ∈ C := by simpa using hv
  obtain ⟨P, hP⟩ := this
  exact ⟨P, hP⟩

theorem artin [IsNoetherianRing O] [Module.Finite O A] (ϖ : O) (a : S → A) (m : ℕ) :
    ∃ M : ℕ, ∀ (z : MvPolynomial S O) (y : A), aeval a z = ϖ ^ M • y →
      ∃ P : MvPolynomial S O, aeval a z = ϖ ^ m • aeval a P := by
  let C : Submodule O A := Subalgebra.toSubmodule (aeval a : MvPolynomial S O →ₐ[O] A).range
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.span {ϖ}) C
  refine ⟨m + k, fun z y e => ?_⟩
  have h1 : aeval a z ∈ (Ideal.span {ϖ}) ^ (m + k) • (⊤ : Submodule O A) ⊓ C := by
    refine ⟨?_, ⟨z, rfl⟩⟩
    rw [e]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self ϖ) _) trivial
  rw [hk _ (Nat.le_add_left k m), Nat.add_sub_cancel] at h1
  have h2 := Submodule.smul_mono (le_refl ((Ideal.span {ϖ}) ^ m))
    (inf_le_right : (Ideal.span {ϖ}) ^ k • (⊤ : Submodule O A) ⊓ C ≤ C) h1
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at h2
  obtain ⟨c, ⟨P, rfl⟩, e2⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h2
  exact ⟨P, e2.symm⟩
end Alg

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem nil_of (T : CompleteNoetherianLocalAlgebra E) (h : Finite T.R) {a : T.R} (ha : a ∈ maximalIdeal T.R) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := T.R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hn
  exact ⟨n, by simpa [hn] using Ideal.pow_mem_pow ha n⟩

theorem satisfiesPointRelations_residual (T : CompleteNoetherianLocalAlgebra E) (hf : Finite T.R) {Y J : Type} [Finite J] (y : Y → T.R) (w : J → Y → Ol l)
    (h : SatisfiesPointRelations T y w) : SatisfiesPointRelations T y (fun j : {j // ∀ b, Rsd T (y b) (residue _ (w j b))} => w j) := by
  classical
  have := Fintype.ofFinite J
  intro B _ u v huv Q hQ
  have ex : ∀ j, ∃ p : MvPolynomial Y (Ol l), IsUnit (eval₂ u (fun a => v (y a)) p) ∧
      ((¬ ∀ b, Rsd T (y b) (residue _ (w j b))) → eval (w j) p = 0) := fun j => by
    by_cases a : ∀ b, Rsd T (y b) (residue _ (w j b))
    · exact ⟨1, by simp, fun b => (b a).elim⟩
    · push Not at a
      obtain ⟨b, hb⟩ := a
      obtain ⟨o, ho⟩ := T.res (y b)
      have hne : rs E o ≠ residue _ (w j b) := fun e => hb ⟨o, ho, e⟩
      refine ⟨X b - C (w j b), ?_, fun _ => by simp⟩
      have e1 : eval₂ u (fun a => v (y a)) (X b - C (w j b)) =
          u (⟨o, o.2.2⟩ - w j b) + v (y b - algebraMap _ T.R o) := by
        rw [eval₂_sub, eval₂_X, eval₂_C, map_sub, map_sub, huv o]; ring
      rw [e1]
      have h1 : IsUnit ((⟨o, o.2.2⟩ : Ol l) - w j b) := by
        rw [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]
        exact hne
      exact IsNilpotent.isUnit_add_left_of_commute ((nil_of T hf ho).map v) (h1.map u) (Commute.all _ _)
  choose p p1 p2 using ex
  have := h B u v huv (Q * ∏ j, p j) fun j => by
    by_cases a : ∀ b, Rsd T (y b) (residue _ (w j b))
    · rw [map_mul, hQ ⟨j, a⟩, zero_mul]
    · rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ j) (p2 j a), mul_zero]
  rw [eval₂_mul, eval₂_prod] at this
  exact (IsUnit.mul_left_eq_zero (Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    fun j _ => p1 j)).1 this

theorem exRing (T : CompleteNoetherianLocalAlgebra E) : ∃ (B : Type) (_ : CommRing B) (u : Ol l →+* B) (v : T.R →+* B),
    Cmp T u v ∧ Function.Injective v := by
  let ι : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right
  let : Algebra (OE E) (Ol l) := ι.toAlgebra
  have : Module.Flat (OE E) (Ol l) := PolarisedDeformation.ca2.flat_of fun b hb => by
    refine (mul_eq_zero.1 hb).resolve_left fun e => l_ne (l := l) ?_
    simpa using congrArg Subtype.val e
  have : IsLocalHom (algebraMap (OE E) (Ol l)) := ⟨fun o ho => unit_iff.2 fun c =>
    (ho.map (residue (Ol l))).ne_zero (res_iff.2 c)⟩
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := OE E) (B := Ol l)
  refine ⟨Ol l ⊗[OE E] T.R, inferInstance, Algebra.TensorProduct.includeLeftRingHom,
    (Algebra.TensorProduct.includeRight : T.R →ₐ[OE E] Ol l ⊗[OE E] T.R).toRingHom, fun o => ?_, ?_⟩
  · change ((⟨o, o.2.2⟩ : Ol l)) ⊗ₜ[OE E] (1 : T.R) = (1 : Ol l) ⊗ₜ[OE E] (algebraMap _ T.R o)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, mul_one]
    rfl
  · exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := OE E) (B := Ol l) T.R

end LocalGlobalTorsion.CoefficientExtensionFamily
end
end
section

open LocalGlobalTorsion LocalGlobalTorsion.T CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace DerivedPatching.TraceCoefficientReduction
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {T : CompleteNoetherianLocalAlgebra E}

theorem hasResidue_add {a a' : T.R} {c c' : kl l} (h : Rsd T a c) (h' : Rsd T a' c') : Rsd T (a + a') (c + c') := by
  obtain ⟨o, m, rfl⟩ := h
  obtain ⟨o', m', rfl⟩ := h'
  exact ⟨o + o', by rw [map_add]; convert add_mem m m' using 1; ring, map_add _ _ _⟩

theorem hasResidue_sub {a a' : T.R} {c c' : kl l} (h : Rsd T a c) (h' : Rsd T a' c') : Rsd T (a - a') (c - c') := by
  obtain ⟨o, m, rfl⟩ := h
  obtain ⟨o', m', rfl⟩ := h'
  exact ⟨o - o', by rw [map_sub]; convert sub_mem m m' using 1; ring, map_sub _ _ _⟩

theorem hasResidue_mul {a a' : T.R} {c c' : kl l} (h : Rsd T a c) (h' : Rsd T a' c') : Rsd T (a * a') (c * c') := by
  obtain ⟨o, m, rfl⟩ := h
  obtain ⟨o', m', rfl⟩ := h'
  refine ⟨o * o', ?_, map_mul _ _ _⟩
  rw [map_mul]
  convert add_mem (Ideal.mul_mem_right a' _ m) (Ideal.mul_mem_left _ (algebraMap _ T.R o) m') using 1
  ring

theorem hasResidue_sq {a : T.R} {c : kl l} (h : Rsd T a c) : Rsd T (a ^ 2) (c ^ 2) := by
  simpa [pow_two] using hasResidue_mul h h

theorem residue_eq_iff_of_hasResidue {a a' : T.R} {c c' : kl l} (h : Rsd T a c) (h' : Rsd T a' c') :
    residue T.R a = residue T.R a' ↔ c = c' := by
  obtain ⟨o, m, rfl⟩ := h
  obtain ⟨o', m', rfl⟩ := h'
  have e : ∀ {a : T.R} {o : OE E}, a - algebraMap _ T.R o ∈ maximalIdeal T.R →
      residue T.R a = residue T.R (algebraMap _ T.R o) := fun m => by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact m
  rw [e m, e m', ← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff, ← sub_eq_zero (a := rs E o), ← map_sub]
  refine ⟨fun hw => ?_, fun hw => T.lam _ (residue_eq_zero_iff_norm_lt_one₃.1 hw)⟩
  by_contra hn
  have hu : IsUnit (o - o') := unit_iff.2 fun q => hn (residue_eq_zero_iff_norm_lt_one₃.2 q)
  exact (mem_maximalIdeal _).1 hw (hu.map (algebraMap _ T.R))

theorem rels {H : Subgroup G} {X J : Type} {x : X → T.R} {t : G → T.R} {r : J → Rep 4 (Ol l)}
    {val : J → X → Ol l} (F : Fam H T 4 x t r val) {B : Type} [CommRing B] (u : Ol l →+* B) (v : T.R →+* B)
    (c : Cmp T u v) (vi : Function.Injective v) {g : G} (hg : g ∈ H) (D0 D1 : X) (sv : ℕ → T.R)
    (hs : ∀ n, sv n = t (g ^ n) - x D0 ^ n - x D1 ^ n)
    (hn : ∀ j, ∃ c2 c3 : Ol l, ∀ n, 0 < n → n < 5 →
      (r j (g ^ n)).val.trace = val j D0 ^ n + val j D1 ^ n + c2 ^ n + c3 ^ n) :
    2 * sv 3 = 3 * sv 1 * sv 2 - sv 1 ^ 3 ∧ 2 * sv 4 = 2 * sv 1 ^ 2 * sv 2 + sv 2 ^ 2 - sv 1 ^ 4 := by
  let W (n : ℕ) : MvPolynomial (X ⊕ H) (Ol l) := MvPolynomial.X (Sum.inr ⟨g ^ n, H.pow_mem hg n⟩) -
    MvPolynomial.X (Sum.inl D0) ^ n - MvPolynomial.X (Sum.inl D1) ^ n
  let ev (j : J) := MvPolynomial.eval (Sum.elim (val j) fun g : H => (r j g).val.trace)
  let φ := MvPolynomial.eval₂Hom u fun a => v (Sum.elim x (fun g : H => t g) a)
  have key : ∀ Q, (∀ j, ev j Q = 0) → φ Q = 0 := fun Q h => F.clo B u v c Q h
  have ej : ∀ j n, ev j (W n) = (r j (g ^ n)).val.trace - val j D0 ^ n - val j D1 ^ n := fun j n => by
    simp [ev, W]
  have et : ∀ n, φ (W n) = v (sv n) := fun n => by
    simp [φ, W, hs]
  have R3 := key (2 * W 3 - 3 * W 1 * W 2 + W 1 ^ 3) fun j => by
    obtain ⟨c2, c3, h⟩ := hn j
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ej]
    rw [h 1 (by omega) (by omega), h 2 (by omega) (by omega), h 3 (by omega) (by omega)]
    ring
  have R4 := key (2 * W 4 - 2 * W 1 ^ 2 * W 2 - W 2 ^ 2 + W 1 ^ 4) fun j => by
    obtain ⟨c2, c3, h⟩ := hn j
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ej]
    rw [h 1 (by omega) (by omega), h 2 (by omega) (by omega), h 4 (by omega) (by omega)]
    ring
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, et] at R3 R4
  refine ⟨vi ?_, vi ?_⟩
  · simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination R3
  · simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination R4
end DerivedPatching.TraceCoefficientReduction
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace DerivedPatching
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
def CoveredByFlatLiftAfterInjection (H : Subgroup G) {n : ℕ} (ρb : Rep n (kl l)) (S : Rep n (Ol l) → Prop) (A : CompleteNoetherianLocalAlgebra E) (ρ : Rep n A.R) : Prop :=
  ∃ (E' : Cf l) (h : E ≤ E') (C : CompleteNoetherianLocalAlgebra E') (B : Type) (_ : CommRing B) (f : C.R →+* B) (j : A.R →+* B) (σ : Rep n C.R),
    FiniteDimensional ℚ_[l] E' ∧ Finite B ∧ Function.Injective j ∧
    (∀ o : OE E, f (algebraMap (OE E') C.R ⟨o, h o.2.1, o.2.2⟩) = j (algebraMap (OE E) A.R o)) ∧
    IsLift E' H ρb (maximalIdeal C.R) σ ∧ (∀ g ∈ H, push f σ g = push j ρ g) ∧
    (∀ c : C.R, (∀ y : PolarisedDeformation.Pt C, y c = 0) → c = 0) ∧
    ∀ (y : PolarisedDeformation.Pt C) (s : Rep n (Ol l)), IsPt H σ (y : C.R →+* Ql l) s → S s
namespace B
def CovOf : Prop := ∀ (l n h : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (A : CompleteNoetherianLocalAlgebra E)
  (ρ : Rep n A.R), At l k P → FiniteDimensional ℚ_[l] E → Large E k P → Finite A.R →
  IsLift E (loc k P) ρb (maximalIdeal A.R) ρ → CoveredByFlatLiftAfterInjection (loc k P) ρb (TameTaylorWilesSystems.Box n h k P) A ρ →
  LocalGlobalTorsion.Cov (loc k P) ρb (TameTaylorWilesSystems.Box n h k P) A ρ
end B
end DerivedPatching
end
end

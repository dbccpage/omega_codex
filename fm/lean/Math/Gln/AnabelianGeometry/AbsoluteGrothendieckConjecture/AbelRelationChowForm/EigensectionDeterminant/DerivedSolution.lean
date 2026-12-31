import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.CoefficientDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.NormalisedSolution

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 PowerSeries
noncomputable section
variable {K : Type} [Field K] [CharZero K] {L : Subfield K} {D : K → K}

theorem coeffsInSubfield₂_der {m : PowerSeries K} (hm : coeffsInSubfield₂ L m) : coeffsInSubfield₂ L (derivative (R := K) m) := fun n => by
  rw [coeff_derivative]; exact L.mul_mem (hm _) (L.add_mem (natCast_mem L n) L.one_mem)

theorem coeffwiseMap_X (hD : isSubfieldDerivation L D) : coeffwiseMap D (X : PowerSeries K) = 0 := by
  rw [← mul_one (X : PowerSeries K), coeffwiseMap_X_mul hD, ← map_one (C (R := K)), coeffwiseMap_C₂ hD, subfieldDerivation_one hD,
    map_zero, mul_zero]

theorem sol_D (hD : isSubfieldDerivation L D) {aa gg m : PowerSeries K} {R : ℕ} {x : K}
    (haa : coeffsInSubfield₂ L aa) (hm : coeffsInSubfield₂ L m) (hx : x ∈ L)
    (hDa : coeffwiseMap D aa = X * derivative (R := K) gg) (hs : solvesRegularSingularOde aa R x m) :
    solvesRegularSingularOde aa R x (coeffwiseMap D m - X * C (D x) * m + gg * m) := by
  unfold solvesRegularSingularOde at hs ⊢
  have e := congrArg (coeffwiseMap D) hs
  have hP : coeffsInSubfield₂ L (C (R : K) + C x * X) :=
    coeffsInSubfield₂_add (coeffsInSubfield₂_C (natCast_mem L R)) (coeffsInSubfield₂_mul (coeffsInSubfield₂_C hx) coeffsInSubfield₂_X)
  have hDP : coeffwiseMap D (C (R : K) + C x * X) = C (D x) * X := by
    rw [coeffwiseMap_add₂ hD (coeffsInSubfield₂_C (natCast_mem L R)) (coeffsInSubfield₂_mul (coeffsInSubfield₂_C hx) coeffsInSubfield₂_X),
      coeffwiseMap_C₂ hD, subfieldDerivation_natCast hD, coeffwiseMap_mul hD (coeffsInSubfield₂_C hx) coeffsInSubfield₂_X, coeffwiseMap_C₂ hD, coeffwiseMap_X hD]
    simp
  rw [coeffwiseMap_add₂ hD (coeffsInSubfield₂_mul coeffsInSubfield₂_X (coeffsInSubfield₂_der hm)) (coeffsInSubfield₂_mul haa hm), coeffwiseMap_X_mul hD,
    coeffwiseMap_der hD hm, coeffwiseMap_mul hD haa hm, hDa, coeffwiseMap_mul hD hP hm, hDP] at e
  simp only [map_sub, map_add, Derivation.leibniz, derivative_X, derivative_C, smul_eq_mul, smul_zero,
    add_zero]
  linear_combination e - (X * C (D x)) * hs + gg * hs

theorem derivation_leading_coeff_eq_neg_mul {mt gt : PowerSeries K} {k : ℕ} (d : K) (hlow : ∀ n < k, coeff n mt = 0)
    (h : coeffwiseMap D mt - X * C d * mt + gt * mt = 0) : D (coeff k mt) = -(constantCoeff gt * coeff k mt) := by
  have e := congrArg (coeff k) h
  rw [map_add, map_sub, (coeff_mul_of_coeff_lt_eq_zero hlow).2, (coeff_mul_of_coeff_lt_eq_zero hlow).2, map_mul, constantCoeff_X,
    zero_mul, zero_mul, sub_zero, map_zero, coeffwiseMap, coeff_mk] at e
  linear_combination e

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant

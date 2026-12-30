import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreExpansion.PolarPartUniqueness
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section G0R
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (c : R)

theorem coeff_algebraMap_mul_laurent (r : R) (g : LaurentSeries R) (n : ℤ) :
    (algebraMap R (LaurentSeries R) r * g).coeff n = r * g.coeff n := by
  rw [laurent_algebraMap_eq_C, laurent_C_eq_single, laurent_coeff_single_mul, sub_zero]

theorem residue_aeval_mul_derivation_legendreX (P : Polynomial R) :
    (Polynomial.aeval (LegendreXSeries c) P * LaurentSeriesDerivation (LegendreXSeries c)).coeff (-1) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, HahnSeries.coeff_add, hp, hq, add_zero]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, mul_assoc, coeff_algebraMap_mul_laurent]
    have h := LaurentSeriesDerivation.leibniz_pow (LegendreXSeries c) (n + 1)
    rw [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, ← map_natCast (algebraMap R (LaurentSeries R))] at h
    have h2 := congrArg (fun f : LaurentSeries R => f.coeff (-1)) h
    simp only [residue_laurentSeriesDerivation, coeff_algebraMap_mul_laurent] at h2
    have hne : ((n + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    rw [(mul_eq_zero.1 h2.symm).resolve_left hne, mul_zero]

theorem isEvenLaurent_aeval_legendreX (P : Polynomial R) : IsEvenLaurentSeries (Polynomial.aeval (LegendreXSeries c) P) :=
  isEvenLaurent_aeval (isEvenLaurent_legendreX c) P

theorem residue_mul_derivation_eq_zero {f g : LaurentSeries R} (hf : f ∈ LegendreCoordinateRing c) (hg : g ∈ LegendreCoordinateRing c) :
    (f * LaurentSeriesDerivation g).coeff (-1) = 0 := by
  obtain ⟨P₁, Q₁, rfl⟩ := exists_normalForm_of_mem_coordinateRing c hf
  obtain ⟨P₂, Q₂, rfl⟩ := exists_normalForm_of_mem_coordinateRing c hg
  set x := LegendreXSeries c
  set y := LegendreYSeries c
  set D := (LaurentSeriesDerivation : Derivation R (LaurentSeries R) (LaurentSeries R))
  have hxE : IsEvenLaurentSeries x := isEvenLaurent_legendreX c
  have hyO : IsOddLaurentSeries y := isOddLaurent_legendreY c
  have hdx : IsOddLaurentSeries (D x) := isOddLaurent_derivation_of_even hxE
  have hdy : IsEvenLaurentSeries (D y) := isEvenLaurent_derivation_of_odd hyO
  have hDg : D (Polynomial.aeval x P₂ + Polynomial.aeval x Q₂ * y) =
      Polynomial.aeval x (Polynomial.derivative P₂) * D x + Polynomial.aeval x Q₂ * D y +
        y * (Polynomial.aeval x (Polynomial.derivative Q₂) * D x) := by
    rw [map_add, Derivation.leibniz, Derivation.map_aeval, Derivation.map_aeval]
    simp only [smul_eq_mul]; ring
  have hy2 : y ^ 2 = Polynomial.aeval x (LegendreCubic c) := legendreY_sq_eq_aeval_cubic c
  have h2 : y * D y + y * D y = Polynomial.aeval x (Polynomial.derivative (LegendreCubic c)) * D x := by
    have := D.leibniz_pow y 2
    rw [hy2, Derivation.map_aeval] at this
    simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one] at this
    rw [this, two_nsmul]
  rw [hDg]
  have key : (Polynomial.aeval x P₁ + Polynomial.aeval x Q₁ * y) *
      (Polynomial.aeval x (Polynomial.derivative P₂) * D x + Polynomial.aeval x Q₂ * D y +
        y * (Polynomial.aeval x (Polynomial.derivative Q₂) * D x)) =
      Polynomial.aeval x (P₁ * Polynomial.derivative P₂ + Q₁ * Polynomial.derivative Q₂ * LegendreCubic c) * D x +
      (Polynomial.aeval x P₁ * Polynomial.aeval x Q₂) * D y +
      (Polynomial.aeval x P₁ * Polynomial.aeval x (Polynomial.derivative Q₂) + Polynomial.aeval x Q₁ *
        Polynomial.aeval x (Polynomial.derivative P₂)) * (y * D x) +
      (Polynomial.aeval x Q₁ * Polynomial.aeval x Q₂) * (y * D y) := by
    simp only [map_add, map_mul]
    linear_combination (Polynomial.aeval x Q₁ * Polynomial.aeval x (Polynomial.derivative Q₂) * D x) * hy2
  rw [key, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add, residue_aeval_mul_derivation_legendreX]
  have t2 : ((Polynomial.aeval x P₁ * Polynomial.aeval x Q₂) * D y).coeff (-1) = 0 :=
    residue_eq_zero_of_isEvenLaurent (isEvenLaurent_mul (isEvenLaurent_mul (isEvenLaurent_aeval_legendreX c P₁) (isEvenLaurent_aeval_legendreX c Q₂)) hdy)
  have t3 : ((Polynomial.aeval x P₁ * Polynomial.aeval x (Polynomial.derivative Q₂) + Polynomial.aeval x Q₁ *
        Polynomial.aeval x (Polynomial.derivative P₂)) * (y * D x)).coeff (-1) = 0 :=
    residue_eq_zero_of_isEvenLaurent (isEvenLaurent_mul (isEvenLaurent_add (isEvenLaurent_mul (isEvenLaurent_aeval_legendreX c _) (isEvenLaurent_aeval_legendreX c _))
      (isEvenLaurent_mul (isEvenLaurent_aeval_legendreX c _) (isEvenLaurent_aeval_legendreX c _))) (isEvenLaurent_odd_mul_odd hyO hdx))
  have t4 : ((Polynomial.aeval x Q₁ * Polynomial.aeval x Q₂) * (y * D y)).coeff (-1) = 0 := by
    have e : ((Polynomial.aeval x Q₁ * Polynomial.aeval x Q₂) * (y * D y + y * D y)).coeff (-1) = 0 := by
      rw [h2, ← mul_assoc, ← map_mul, ← map_mul]; exact residue_aeval_mul_derivation_legendreX c _
    rw [mul_add, HahnSeries.coeff_add] at e
    have : (2 : R) * ((Polynomial.aeval x Q₁ * Polynomial.aeval x Q₂) * (y * D y)).coeff (-1) = 0 := by
      rw [two_mul]; exact e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  rw [t2, t3, t4]; ring

theorem finsum_mul_coeff_neg_mul_coeff_eq_zero {f g : LaurentSeries R} (hf : f ∈ LegendreCoordinateRing c) (hg : g ∈ LegendreCoordinateRing c) :
    ∑ᶠ i : ℤ, (i : R) * (f.coeff (-i) * g.coeff i) = 0 := by
  have h := residue_mul_derivation_eq_zero c hf hg
  rw [laurent_coeff_mul_eq_finsum] at h
  simp only [laurentSeriesDerivation_apply, laurent_coeff_derivative₂] at h
  rw [← finsum_comp_equiv (Equiv.neg ℤ)] at h
  rw [← h]
  refine finsum_congr fun i => ?_
  simp only [Equiv.neg_apply]
  rw [show -1 - -i + 1 = i by ring]
  push_cast; ring

end G0R
end PadicSections.G.LocalCurveModels

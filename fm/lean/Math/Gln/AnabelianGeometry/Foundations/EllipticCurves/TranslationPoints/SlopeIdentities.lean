import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.UnitClass
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Defs
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.InverseCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem sq_sub_chord_line_sq_eq_prod {la : S} {p t : Pt la} {xp yp xt yt : S} (hp : HasAffineCoordinates₂ p xp yp) (ht : HasAffineCoordinates₂ t xt yt) (hx : xp ≠ xt)
    (x : K) : (C.c ((yp - yt) / (xp - xt)) * (x - C.c xp) + C.c yp) ^ 2 -
      (x ^ 3 - (1 + C.c la) * x ^ 2 + C.c la * x) =
      -((x - C.c xp) * (x - C.c xt) * (x - C.c (((yp - yt) / (xp - xt)) ^ 2 + (1 + la) - xp - xt))) := by
  obtain ⟨hnp, -⟩ := hp
  obtain ⟨hnt, -⟩ := ht
  have h := WeierstrassCurve.Affine.addPolynomial_slope hnp.1 hnt.1 (fun h => hx h.1)
  have h2 := congrArg (Polynomial.eval₂ C.c x) h
  simp only [WeierstrassCurve.Affine.addPolynomial, WeierstrassCurve.Affine.linePolynomial,
    WeierstrassCurve.Affine.polynomial, WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.addX, LegendreAffineCurve,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_neg, map_add, map_sub, map_mul, map_neg, map_one,
    map_zero, map_pow, map_div₀, Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_neg, Polynomial.eval₂_zero,
    Polynomial.eval₂_one, Polynomial.eval_add] at h2 ⊢
  linear_combination h2


theorem fraction_difference_quotient_identities {la : S} {x y : K} (hc : y ^ 2 = x * (x - 1) * (x - C.c la)) {p t : Pt la} {xp yp xt yt : S}
    (hp : HasAffineCoordinates₂ p xp yp) (ht : HasAffineCoordinates₂ t xt yt) (hx : xp ≠ xt) {ip it iq : K} (hip : (x - C.c xp) * ip = 1)
    (hit : (x - C.c xt) * it = 1) (hiq : (x - C.c (((yp - yt) / (xp - xt)) ^ 2 + (1 + la) - xp - xt)) * iq = 1) :
    ((y + C.c yt) * it - (y + C.c yp) * ip) * C.c (xt - xp)⁻¹ =
        (y + C.c ((yp - yt) / (xp - xt)) * (x - C.c xp) + C.c yp) * ip * it ∧
      (y + C.c (-(((yp - yt) / (xp - xt)) * ((((yp - yt) / (xp - xt)) ^ 2 + (1 + la) - xp - xt) - xp) + yp))) * iq - C.c ((yp - yt) / (xp - xt)) =
        (y - C.c ((yp - yt) / (xp - xt)) * (x - C.c xp) - C.c yp) * iq ∧
      (y + C.c ((yp - yt) / (xp - xt)) * (x - C.c xp) + C.c yp) * ip * it * ((y - C.c ((yp - yt) / (xp - xt)) * (x - C.c xp) - C.c yp) * iq) = 1 := by
  have hd : xt - xp ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hd' : xp - xt ≠ 0 := sub_ne_zero.mpr hx
  have s1 : (xt - xp)⁻¹ * (xt - xp) = 1 := inv_mul_cancel₀ hd
  have s2 : (xt - xp)⁻¹ * (yt - yp) = ((yp - yt) / (xp - xt)) := by field_simp; ring
  have s3 : (xt - xp)⁻¹ * (yp * xt - yt * xp) = yp - ((yp - yt) / (xp - xt)) * xp := by field_simp; ring
  have S1 := congrArg C.c s1
  have S2 := congrArg C.c s2
  have S3 := congrArg C.c s3
  simp only [map_mul, map_sub, map_one] at S1 S2 S3
  have hL := sq_sub_chord_line_sq_eq_prod C hp ht hx x
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (ip * it * y) * S1 + (ip * it * x) * S2 + (ip * it) * S3 -
      (C.c (xt - xp)⁻¹ * (y + C.c yt) * it) * hip + (C.c (xt - xp)⁻¹ * (y + C.c yp) * ip) * hit
  · simp only [map_neg, map_add, map_mul, map_sub, map_one] at hiq ⊢
    linear_combination C.c ((yp - yt) / (xp - xt)) * hiq
  · linear_combination (ip * it * iq) * hc - (ip * it * iq) * hL +
      ((x - C.c xt) * it * ((x - C.c (((yp - yt) / (xp - xt)) ^ 2 + (1 + la) - xp - xt)) * iq)) * hip + ((x - C.c (((yp - yt) / (xp - xt)) ^ 2 + (1 + la) - xp - xt)) * iq) * hit + hiq

end D
end PadicSections.G.LocalCurveModels

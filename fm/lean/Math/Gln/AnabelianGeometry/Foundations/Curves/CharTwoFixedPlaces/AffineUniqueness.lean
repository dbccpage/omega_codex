import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.AffineUniquenessStatement
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.UniquenessCriterion

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem kloostermanAffinePlaceUnique_holds : KloostermanAffinePlaceUnique := by
  intro k _ _ _ N _hN c hc Y _ _ z y hz hrel hgen a b ha hab V W hV1 hV2 hW1 hW2
  have hchY : CharP Y 2 := charP_of_injective_algebraMap (algebraMap k Y).injective 2
  have h2 : (2 : Y) = 0 := by exact_mod_cast CharP.cast_eq_zero Y 2
  have hz0 : z ≠ 0 := by
    intro h0
    exact hz (h0 ▸ (map_zero (algebraMap k Y)) ▸ isAlgebraic_algebraMap (0 : k))
  set s : k := a ^ N + (c / a) ^ N with hs
  set F : k[X] := X ^ (2 * N) + C (c ^ N) - C s * X ^ N with hF
  have hFa : F.eval a = 0 := by
    simp only [hF, hs, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_mul]
    rw [div_pow]
    field_simp
    ring
  set g := F /ₘ (X - C a) with hgdef
  have hg : (X - C a) * g = F := mul_divByMonic_eq_iff_isRoot.2 hFa
  have eg : (z - algebraMap k Y a) * aeval z g =
      z ^ (2 * N) + algebraMap k Y c ^ N - algebraMap k Y s * z ^ N := by
    have := congrArg (aeval z) hg
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, hF] at this
    rw [this]
  have e1 : z ^ N * (y ^ 2 + y) = z ^ (2 * N) + algebraMap k Y c ^ N := by
    rw [hrel, div_pow, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ hz0), two_mul, pow_add]
  have hab' : algebraMap k Y b ^ 2 + algebraMap k Y b = algebraMap k Y s := by
    rw [← map_pow, ← map_add, hab]
  have hvz : ∀ T : B.HPlace k Y, T.1.valuation (z - algebraMap k Y a) < 1 → T.1.valuation z = 1 := by
    intro T hT
    have h := Valuation.map_add_eq_of_lt_right T.1.valuation
      (x := z - algebraMap k Y a) (y := algebraMap k Y a) (by rw [PadicSections.V.CPDeg1_vconst T ha]; exact hT)
    rwa [sub_add_cancel, PadicSections.V.CPDeg1_vconst T ha] at h
  have hvw : ∀ T : B.HPlace k Y, T.1.valuation (y - algebraMap k Y b) < 1 →
      T.1.valuation (y - algebraMap k Y b + 1) = 1 := by
    intro T hT
    have h := Valuation.map_add_eq_of_lt_right T.1.valuation
      (x := y - algebraMap k Y b) (y := 1) (by rw [map_one]; exact hT)
    rwa [map_one] at h
  set tu : AffineCoordinateSubring (k := k) z y :=
    (BivariateAeval (k := k) z y).rangeRestrict ((X - C (C b) + 1) * C (X ^ N)) with htu
  have htuY : (tu : Y) = (y - algebraMap k Y b + 1) * z ^ N := by
    rw [htu, RingHom.coe_rangeRestrict, map_mul, map_add, map_sub, map_one, bivariateAeval_X,
      bivariateAeval_CC, bivariateAeval_C]
    simp
  have ht : tu ∉ AffinePointIdeal z y a b := by
    intro hM
    obtain ⟨-, kV2, -⟩ := HhpFixUniqA_key z y a b V hV1 hV2
    have := kV2 _ hM
    rw [htuY, map_mul, map_pow, hvw V hV2, hvz V hV1] at this
    simp at this
  refine place_unique_of_smooth_affine_point k Y z y hz hgen a b V W ⟨hV1, hV2⟩ ⟨hW1, hW2⟩ tu ht g ?_
  apply Subtype.ext
  push_cast
  rw [htuY, coe_rangeRestrict_snd_sub_const, coe_rangeRestrict_fst_sub_const, RingHom.coe_rangeRestrict, bivariateAeval_C, eg]
  linear_combination e1 + z ^ N * hab' + (-(y * algebraMap k Y b * z ^ N) - z ^ N * algebraMap k Y b + z ^ N * algebraMap k Y s) * h2

end G
end PadicSections

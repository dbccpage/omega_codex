import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.CongruencesAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.KernelOfReduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ResidueFieldOfClosedField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.Main

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem placeReductionUnique₂_of (hU : CurvePointPlaceUnique.{u}) : PlaceReductionUnique₂.{u} := by
  intro Om _ _ O fO g F Fb _ _ _ _ C Cb hG V W W' h h'
  have := isAlgClosed_residueField_valuationSubring₇ O
  have hSb := reduced_curve_smooth hG
  have hUb := fun X X' => hU _ Fb _ g Cb hSb X X'
  have c2 : ∀ (u w : IsLocalRing.ResidueField O), Cb.IsSecondChartPoint g W u w → Cb.IsSecondChartPoint g W' u w → W = W' := by
    intro u w h1 h2
    by_cases hu : u = 0
    · subst hu; exact (hUb W W').2 w h1 h2
    · exact (hUb W W').1 _ _ (firstChart_of_secondChart Cb g W u w h1 hu) (firstChart_of_secondChart Cb g W' u w h2 hu)
  have mix : ∀ (X X' : PadicSections.B.HPlace (IsLocalRing.ResidueField O) Fb) (a b u w : O),
      C.IsFirstChartPoint V a b → C.IsSecondChartPoint g V u w →
      Cb.IsFirstChartPoint X (IsLocalRing.residue O a) (IsLocalRing.residue O b) →
      Cb.IsSecondChartPoint g X' (IsLocalRing.residue O u) (IsLocalRing.residue O w) → X = X' := by
    intro X X' a b u w hab huw h1 h2
    have e1 : (a : Om) * u = 1 := coord_mul_eq_one_of_both_charts C g V a b u w hab huw
    have ha0 : (a : Om) ≠ 0 := fun h0 => by rw [h0, zero_mul] at e1; exact zero_ne_one e1
    have hsw := secondChart_of_firstChart C g V a b hab ha0
    have hw : (w : Om) = b / a ^ (g + 1) := S4Nrm1_uniq V (C.y / C.x ^ (g + 1)) _ _ huw.2 hsw.2
    have eO : a * u = 1 := Subtype.ext (by simpa using e1)
    have eW : w * a ^ (g + 1) = b := Subtype.ext (by
      push_cast
      rw [hw, div_mul_cancel₀ _ (pow_ne_zero _ ha0)])
    have eR1 : IsLocalRing.residue O u * IsLocalRing.residue O a = 1 := by
      rw [← map_mul, mul_comm, eO, map_one]
    have eR2 : IsLocalRing.residue O w * IsLocalRing.residue O a ^ (g + 1) =
        IsLocalRing.residue O b := by
      rw [← map_pow, ← map_mul, eW]
    have hu0 : IsLocalRing.residue O u ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at eR1; exact zero_ne_one eR1
    have hinv : (IsLocalRing.residue O u)⁻¹ = IsLocalRing.residue O a :=
      inv_eq_of_mul_eq_one_right eR1
    have h3 := firstChart_of_secondChart Cb g X' _ _ h2 hu0
    rw [div_eq_mul_inv, ← inv_pow, hinv, eR2] at h3
    exact (hUb X X').1 _ _ h1 h3
  rcases h with ⟨a, b, hV, hW⟩ | ⟨u, w, hV, hW⟩ <;>
    rcases h' with ⟨a', b', hV', hW'⟩ | ⟨u', w', hV', hW'⟩
  · obtain rfl := integral_const_eq_of_congr_at_place V C.x a a' hV.1 hV'.1
    obtain rfl := integral_const_eq_of_congr_at_place V C.y b b' hV.2 hV'.2
    exact (hUb W W').1 _ _ hW hW'
  · exact mix W W' a b u' w' hV hV' hW hW'
  · exact (mix W' W a' b' u w hV' hV hW' hW).symm
  · obtain rfl := integral_const_eq_of_congr_at_place V C.x⁻¹ u u' hV.1 hV'.1
    obtain rfl := integral_const_eq_of_congr_at_place V (C.y / C.x ^ (g + 1)) w w' hV.2 hV'.2
    exact c2 _ _ hW hW'

theorem placeReductionUnique₂_holds : PlaceReductionUnique₂.{u} := placeReductionUnique₂_of curvePointPlaceUnique_holds

end K
end PadicSections

end

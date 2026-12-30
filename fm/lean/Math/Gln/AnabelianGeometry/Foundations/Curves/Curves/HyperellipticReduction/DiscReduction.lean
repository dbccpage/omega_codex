import Mathlib
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.DiscReduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionUnique
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.PlaceAtPointExists

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem discPlacesCommonReduction_holds : PadicSections.J.DiscPlacesCommonReduction.{u} := by
  intro Om _ _ O fO g F _ _ Fb _ _ C Cb hG
  have := isAlgClosed_residueField_valuationSubring₇ O
  have hSb := reduced_curve_smooth hG
  have hEb := curvePointHasPlace_holds _ Fb _ g Cb hSb
  have hU := fun V X X' => placeReductionUnique₂_holds Om O fO g F Fb C Cb hG V X X'
  have pt1 : ∀ (B : PadicSections.B.HPlace Om F) (a b : O), C.IsFirstChartPoint B a b →
      ∃ W, Cb.IsFirstChartPoint W (IsLocalRing.residue O a) (IsLocalRing.residue O b) := by
    intro B a b hB
    have hon := congrArg (IsLocalRing.residue O) (S4Nrm4_on C B a b hB)
    rw [map_pow, ← eval₂_at_apply, ← eval_map] at hon
    exact hEb.1 _ _ hon
  refine ⟨fun A B d h => ?_, fun B a b W hB hW => ?_⟩
  · rcases h with ⟨a, b, a', b', hA, hB, hra, hrb, -⟩ | ⟨u, w, u', w', hA, hB, hu, hu', hw, -⟩
    · obtain ⟨W, hW⟩ := pt1 A a b hA
      have hBW : KRedPt C Cb g B W := Or.inl ⟨a', b', hB, by rwa [← hra, ← hrb]⟩
      exact ⟨W, Or.inl ⟨a, b, hA, hW⟩, hBW, fun W' h' => hU B W' W h' hBW⟩
    · obtain ⟨W, hW⟩ := hEb.2 _ (S4Nrm4_inf hG.2.2.1 C A u w hA hu)
      have hBW : KRedPt C Cb g B W := Or.inr ⟨u', w', hB, by rwa [hu', ← hw]⟩
      exact ⟨W, Or.inr ⟨u, w, hA, by rwa [hu]⟩, hBW, fun W' h' => hU B W' W h' hBW⟩
  · obtain ⟨W0, hW0⟩ := pt1 B a b hB
    rw [hU B W W0 hW (Or.inl ⟨a, b, hB, hW0⟩)]
    exact hW0

end K
end PadicSections

end

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem exists_valuationSubring_notMem_of_nonconstant {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] {h : F}
    (hh : h ∉ Set.range (algebraMap K F)) :
    ∃ V : ValuationSubring F, (∀ c : K, algebraMap K F c ∈ V) ∧ h ∉ V := by
  have hni : h ∉ (integralClosure K F).toSubring := by
    intro hm
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
      (K := integralClosure K F)).2 ⟨h, hm⟩
    exact hh ⟨c, by simpa using congrArg Subtype.val hc⟩
  obtain ⟨V, hV, hhV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hni
  exact ⟨V, fun c => hV ((integralClosure K F).algebraMap_mem c), hhV⟩

theorem exists_isUnif_of_smooth (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) {K F : Type u} [Field K]
    [IsAlgClosed K] [Field F] [Algebra K F] {f : K[X]} {g : ℕ} (C : KCurve K F f)
    (hs : KSmooth f g) (P : B.HPlace K F) : ∃ t : F, B.IsUnif P t := by
  obtain ⟨u1, u2, u3, u4⟩ := hUnif K F f g C hs P
  rcases hPt K F f g C hs P with ⟨a, b, hab⟩ | ⟨w, hw⟩
  · by_cases hb : b = 0
    · subst hb; exact ⟨_, u2 a hab⟩
    · exact ⟨_, u1 a b hab hb⟩
  · by_cases hw0 : w = 0
    · subst hw0; exact ⟨_, u4 hw⟩
    · exact ⟨_, u3 w hw hw0⟩

theorem hyperellipticPolelessConstant_of (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) : HyperellipticPolelessConstant.{u} := by
  intro K F _ _ _ _ f g C hs h hL
  by_contra hh
  obtain ⟨V, hVK, hhV⟩ := exists_valuationSubring_notMem_of_nonconstant hh
  have hVt : V ≠ ⊤ := fun e => hhV (e ▸ ValuationSubring.mem_top h)
  let P : B.HPlace K F := ⟨V, hVK, hVt⟩
  obtain ⟨t, ht⟩ := exists_isUnif_of_smooth hPt hUnif C hs P
  have h1 := hL P t ht
  simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at h1
  exact hhV ((V.valuation_le_one_iff h).1 h1)

end K
end PadicSections

end

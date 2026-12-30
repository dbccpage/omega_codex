import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.SimplePolesExistence
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.ShiftedOrders
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.DoubleZerosFinite
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.DifferentialNonzero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_const_one_le_divisor_sub [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F) {f : F} (hf : f ∈ V.1) :
    ∃ c : k, ∀ R : HDiv k F, IsDivOf k F (f - algebraMap k F c) R → 1 ≤ R V := by
  obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hF V hf
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k F hF).2.1 V
  exact ⟨c, fun R hR => PadicSections.K.one_le_of_isDivOf_of_valuation_lt_one hR ht hc⟩

theorem inL_sub_single_two_of_double_zero [IsAlgClosed k] (S : Finset (HPlace k F)) {h : F} (hh : InL (ReducedDivisorOfSupport S) h)
    {x : HPlace k F} (hx : x ∉ S) (c : k) {R : HDiv k F}
    (hR : IsDivOf k F (h - algebraMap k F c) R) (h2 : 2 ≤ R x) :
    InL (ReducedDivisorOfSupport S - Finsupp.single x 2) (h - algebraMap k F c) := by
  classical
  intro V t ht
  by_cases hV : V = x
  · subst hV
    rw [hR V t ht, Finsupp.sub_apply, reducedDivisorOfSupport_apply, if_neg hx, Finsupp.single_eq_same]
    exact (Y.valuation_unif_zpow_le_iff₆ ht).2 (by omega)
  · have h0 : (Finsupp.single x (2 : ℤ)) V = 0 := by rw [Finsupp.single_apply, if_neg (Ne.symm hV)]
    rw [Finsupp.sub_apply, h0, sub_zero]
    have hE : 0 ≤ ReducedDivisorOfSupport S V := by rw [reducedDivisorOfSupport_apply]; split_ifs <;> omega
    have h1 := hh V t ht
    have hc : V.1.valuation (algebraMap k F c) ≤ V.1.valuation t ^ (-(ReducedDivisorOfSupport S V)) := by
      have := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
      refine this.trans ?_
      rw [← zpow_zero (V.1.valuation t)]
      exact (Y.valuation_unif_zpow_le_iff₆ ht).2 (by omega)
    exact (Valuation.map_sub _ _ _).trans (max_le h1 hc)

end G
end PadicSections

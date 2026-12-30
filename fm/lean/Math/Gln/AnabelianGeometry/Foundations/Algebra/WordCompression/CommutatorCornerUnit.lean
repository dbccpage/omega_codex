import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.InverseGenerates

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (h3 : 3 ≤ qq X) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel)
  (j N : ℕ) (hN1 : 1 ≤ N) (hN : (qq X - 1) ∣ N)
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3))
      (PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x) =
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x)

include hX in
theorem closure_unit_mul_inv_eq_top (ra rd : BaseWittLevelRing X om (j + 1)) (ua : IsUnit ra) (ud : IsUnit rd) (hra : QuotPowReduction (W0 X om) (p : W0 X om) j ra = -1)
    (hrd : QuotPowReduction (W0 X om) (p : W0 X om) j rd = cK X om 1 - 1) :
    Subring.closure {((ua.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) * ((ud.unit⁻¹ : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1))} = ⊤ := by
  apply closure_eq_top_of_closure_quotPowReduction X om j
  apply closure_eq_top_of_mul_eq_one X hX om
  have hi : QuotPowReduction (W0 X om) (p : W0 X om) j (ud.unit : BaseWittLevelRing X om (j + 1)) * QuotPowReduction (W0 X om) (p : W0 X om) j ((ud.unit⁻¹ : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [IsUnit.unit_spec ud, hrd] at hi
  rw [map_mul, IsUnit.unit_spec ua, hra]
  linear_combination hi

include hX in
theorem closure_unit_mul_inv_eq_top_of_sub_one (ra rd : BaseWittLevelRing X om (j + 1)) (ua : IsUnit ra) (ud : IsUnit rd) (hra : QuotPowReduction (W0 X om) (p : W0 X om) j ra = -cK X om 1)
    (hrd : QuotPowReduction (W0 X om) (p : W0 X om) j rd = 1 - cK X om 1) :
    Subring.closure {((ua.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) * ((ud.unit⁻¹ : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1))} = ⊤ := by
  apply closure_eq_top_of_closure_quotPowReduction X om j
  apply closure_eq_top_of_sub_one_mul_sub_one_eq_one X hX om
  have hi : QuotPowReduction (W0 X om) (p : W0 X om) j (ud.unit : BaseWittLevelRing X om (j + 1)) * QuotPowReduction (W0 X om) (p : W0 X om) j ((ud.unit⁻¹ : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [IsUnit.unit_spec ud, hrd] at hi
  rw [map_mul, IsUnit.unit_spec ua, hra]
  linear_combination (cK X om 1) * hi

theorem isUnit_commutator_corner (a d a' d' x : BaseWittLevelRing X om (j + 1)) (ua : IsUnit a) (ud : IsUnit d) (ua' : IsUnit a') (ud' : IsUnit d')
    (hnum : IsUnit (QuotPowReduction (W0 X om) (p : W0 X om) j (x * d' - a' * x))) :
    IsUnit ((((ua.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) * 0 + x * ((ud'.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) -
      ((ua'.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) * x - 0 * ((ud.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1))) *
      ((ud.unit⁻¹ : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) * ((ud'.unit⁻¹ : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1))) := by
  rw [IsUnit.unit_spec ud', IsUnit.unit_spec ua']
  have e : ((ua.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) * 0 + x * d' - a' * x - 0 * ((ud.unit : (BaseWittLevelRing X om (j + 1))ˣ) : BaseWittLevelRing X om (j + 1)) = x * d' - a' * x := by ring
  rw [e]
  exact ((isUnit_of_isUnit_quotPowReduction X om j _ hnum).mul (Units.isUnit _)).mul (Units.isUnit _)

end Hzk
end G
end PadicSections

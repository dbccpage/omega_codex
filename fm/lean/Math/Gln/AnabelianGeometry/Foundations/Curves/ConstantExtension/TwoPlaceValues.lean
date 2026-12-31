import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsion
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions

noncomputable section

namespace PadicSections
namespace G
namespace TwoPlaceUnits

open B V

open FrobeniusTraceConstantExtension

variable {Om F : Type} [Field Om] [IsAlgClosed Om] [Field F] [Algebra Om F]

theorem unif (hF : IsFunField Om F) (V : HPlace Om F) : ∃ t : F, IsUnif V t :=
  (CBaseT_base Om F hF).2.1 V

theorem const (hF : IsFunField Om F) {f : F} (hf : IsDivOf Om F f 0) :
    ∃ c : Om, algebraMap Om F c = f :=
  exists_const_of_isDivOf_zero CBaseT_base hF hf

theorem val_one (hF : IsFunField Om F) {f : F} {D : HDiv Om F} (hf : IsDivOf Om F f D)
    (P : HPlace Om F) (hP : D P = 0) : P.1.valuation f = 1 := by
  obtain ⟨t, ht⟩ := unif hF P
  rw [hf P t ht, hP, zpow_zero]

theorem prod_two (eta P : HPlace Om F) (c : Om) (hc : c ≠ 0) :
    (Finsupp.single eta (1 : ℤ) - Finsupp.single P 1).prod (fun _ n => c ^ n) = 1 := by
  rw [sub_eq_add_neg, Finsupp.prod_add_index' (fun _ => zpow_zero c)
    (fun _ a b => zpow_add₀ hc a b), ← Finsupp.single_neg,
    Finsupp.prod_single_index (h := fun _ (n : ℤ) => c ^ n) (zpow_zero c),
    Finsupp.prod_single_index (h := fun _ (n : ℤ) => c ^ n) (zpow_zero c)]
  rw [zpow_neg, zpow_one, mul_inv_cancel₀ hc]

theorem unit_const (eta P : HPlace Om F) {c : Om} (hc : c ≠ 0) :
    UnitAt2 eta P (algebraMap Om F c) :=
  ⟨place_valuation_nonzero_const eta hc, place_valuation_nonzero_const P hc⟩

theorem ev_const (eta P : HPlace Om F) (ev : F → Om)
    (hev : ∀ f, UnitAt2 eta P f → ev f ≠ 0 ∧
      IsValueOnDivisor f (Finsupp.single eta 1 - Finsupp.single P 1) (ev f))
    {c : Om} (hc : c ≠ 0) : ev (algebraMap Om F c) = 1 := by
  obtain ⟨cv, hcv, hz⟩ := (hev _ (unit_const eta P hc)).2
  rw [hz, ← prod_two eta P c hc]
  refine Finsupp.prod_congr fun V hV => ?_
  rw [valueAtPlace_unique (hcv V hV).1 (ResidueValueDivisor.isVal_algebraMap V c)]

end TwoPlaceUnits
end G
end PadicSections

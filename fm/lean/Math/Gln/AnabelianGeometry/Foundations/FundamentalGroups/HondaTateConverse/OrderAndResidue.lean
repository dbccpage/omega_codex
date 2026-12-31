import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.FunctionFieldData
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.IdeleDivisor

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PlaceOrderResidue

open B FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def placeOrder₄ (hF : IsFunField ka K) (V : HPlace ka K) (a : Kˣ) : ℤ :=
  (IdeleDivisorExistence.ord_ex hF V (a : K) a.ne_zero).choose

theorem valuation_eq_zpow_placeOrder (hF : IsFunField ka K) (V : HPlace ka K) (a : Kˣ) {t : K} (ht : IsUnif V t) :
    V.1.valuation (a : K) = V.1.valuation t ^ placeOrder₄ hF V a :=
  (IdeleDivisorExistence.ord_ex hF V (a : K) a.ne_zero).choose_spec t ht

theorem placeOrder_eq_of_valuation_eq (hF : IsFunField ka K) (V : HPlace ka K) (a : Kˣ) {t : K} (ht : IsUnif V t)
    (n : ℤ) (h : V.1.valuation (a : K) = V.1.valuation t ^ n) : placeOrder₄ hF V a = n := by
  rw [valuation_eq_zpow_placeOrder hF V a ht] at h
  exact (PrincipalDivisorDegreeZero₃.valuation_unif_zpow_eq_zpow_iff ht _ _).1 h

theorem placeOrder_mul (hF : IsFunField ka K) (V : HPlace ka K) (a b : Kˣ) {t : K} (ht : IsUnif V t) :
    placeOrder₄ hF V (a * b) = placeOrder₄ hF V a + placeOrder₄ hF V b := by
  apply placeOrder_eq_of_valuation_eq hF V _ ht
  rw [Units.val_mul, map_mul, valuation_eq_zpow_placeOrder hF V a ht, valuation_eq_zpow_placeOrder hF V b ht,
    zpow_add₀ (B.Voc_unif_ne_zero V ht)]

variable (hF : IsFunField ka K) (pi : HPlace ka K → Kˣ) (hpi : ∀ V, IsUnif V (pi V : K))

def nrm (V : HPlace ka K) (a : Kˣ) : Kˣ := a * pi V ^ (-(placeOrder₄ hF V a))

include hpi in
theorem nrm_mem (V : HPlace ka K) (a : Kˣ) : nrm hF pi V a ∈ V.1.unitGroup := by
  rw [ValuationSubring.mem_unitGroup_iff, nrm, Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val,
    map_zpow₀, valuation_eq_zpow_placeOrder hF V a (hpi V), ← zpow_add₀ (B.Voc_unif_ne_zero V (hpi V))]
  simp

include hpi in
theorem nrm_mul (V : HPlace ka K) (a b : Kˣ) :
    nrm hF pi V (a * b) = nrm hF pi V a * nrm hF pi V b := by
  simp only [nrm, placeOrder_mul hF V a b (hpi V), neg_add, zpow_add]
  ac_rfl

def unitPartResidue (V : HPlace ka K) (a : Kˣ) : (PlaceResidueField ka K V)ˣ :=
  Units.map (IsLocalRing.residue V.1 : V.1 →* PlaceResidueField ka K V)
    (V.1.unitGroupMulEquiv ⟨nrm hF pi V a, nrm_mem hF pi hpi V a⟩)

theorem unitPartResidue_mul (V : HPlace ka K) (a b : Kˣ) :
    unitPartResidue hF pi hpi V (a * b) = unitPartResidue hF pi hpi V a * unitPartResidue hF pi hpi V b := by
  rw [unitPartResidue, unitPartResidue, unitPartResidue, ← map_mul, ← map_mul]
  congr 2
  exact Subtype.ext (nrm_mul hF pi hpi V a b)

end PlaceOrderResidue
end G
end PadicSections

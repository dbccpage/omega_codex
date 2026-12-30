import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSymmetry.ResidueRelation

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def CanonicalSignUnit (Φ : C.Frm) (V : C.CurvePlace₂) : Ωˣ := (-1 : Ωˣ) ^ (FrameSignExponent Φ V (2 • C.κ))

theorem canonicalSignUnit_val (Φ : C.Frm) (V : C.CurvePlace₂) : (CanonicalSignUnit Φ V : Ω) = sg Φ (2 • C.κ) V := by
  rw [sg_eq_neg_one_pow_frameSignExponent, CanonicalSignUnit, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]

theorem frameSign_mul_self (Φ : C.Frm) (Z : C.Dv) (V : C.CurvePlace₂) : sg Φ Z V * sg Φ Z V = (1 : Ω) := by
  have h1 : (-1 : Ω) ≠ 0 := neg_ne_zero.2 one_ne_zero
  rw [sg_eq_neg_one_pow_frameSignExponent, ← zpow_add₀ h1, ← two_mul, zpow_mul]
  norm_num

def UnitPowerProduct (u : C.CurvePlace₂ → Ωˣ) (D : C.Dv) : Ωˣ := D.prod fun V n => u V ^ n

theorem unitPowerProduct_sub (u : C.CurvePlace₂ → Ωˣ) (Z : C.Dv) (V : C.CurvePlace₂) :
    (UnitPowerProduct u (Z - C.pnt V) : Ω) * (u V : Ω) = UnitPowerProduct u Z := by
  have h : UnitPowerProduct u Z = UnitPowerProduct u (Z - C.pnt V) * UnitPowerProduct u (C.pnt V) := by
    unfold UnitPowerProduct
    rw [← Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _), sub_add_cancel]
  have h2 : UnitPowerProduct u (C.pnt V) = u V := by
    unfold UnitPowerProduct pnt
    rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
  rw [h, h2, Units.val_mul]

end Cv

end PadicSections.G.ThetaVarieties

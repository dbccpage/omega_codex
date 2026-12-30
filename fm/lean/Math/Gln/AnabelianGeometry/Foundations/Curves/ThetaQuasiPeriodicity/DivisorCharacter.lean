import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.SignSymmetry

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace DivisorProductCharacter

open PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem divisor_prod_zpow_add (w : C.CurvePlace₂ → Ω) (hw : ∀ V, w V ≠ 0) (X X' : C.Dv) :
    ((X + X').prod fun V n => w V ^ n) = (X.prod fun V n => w V ^ n) * (X'.prod fun V n => w V ^ n) :=
  Finsupp.prod_add_index' (fun V => zpow_zero _) (fun V a b => zpow_add₀ (hw V) a b)

theorem divisor_prod_mul_zpow (w w' : C.CurvePlace₂ → Ω) (X : C.Dv) :
    (X.prod fun V n => (w V * w' V) ^ n) = (X.prod fun V n => w V ^ n) * (X.prod fun V n => w' V ^ n) := by
  unfold Finsupp.prod
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun V _ => mul_zpow _ _ _

theorem divisor_prod_zpow_ne_zero (w : C.CurvePlace₂ → Ω) (hw : ∀ V, w V ≠ 0) (X : C.Dv) : (X.prod fun V n => w V ^ n) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun V _ => zpow_ne_zero _ (hw V)

theorem prod_const {a : Ω} (ha : a ≠ 0) (s : Finset C.CurvePlace₂) (n : C.CurvePlace₂ → ℤ) :
    ∏ V ∈ s, a ^ n V = a ^ (∑ V ∈ s, n V) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, zpow_add₀ ha]

theorem divisor_prod_const_zpow_eq_one_of_deg_zero (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {a : Ω} (ha : a ≠ 0) {X : C.Dv} (hX : X ∈ B.DegreeZeroDivisors Ω C.F) :
    (X.prod fun _ n => a ^ n) = 1 := by
  unfold Finsupp.prod
  rw [prod_const ha, FrameSignBilinear.sum_deg hc Φ hX, zpow_zero]

def divisorCharacter (w : C.CurvePlace₂ → Ω) (hw : ∀ V, w V ≠ 0) : C.Dv →+ Additive Ωˣ where
  toFun X := Additive.ofMul (Units.mk0 _ (divisor_prod_zpow_ne_zero w hw X))
  map_zero' := by
    apply Additive.toMul.injective
    ext
    simp [Finsupp.prod]
  map_add' X X' := by
    apply Additive.toMul.injective
    ext
    simp only [toMul_ofMul, toMul_add, Units.val_mul, Units.val_mk0]
    exact divisor_prod_zpow_add w hw X X'

theorem val_divisorCharacter (w : C.CurvePlace₂ → Ω) (hw : ∀ V, w V ≠ 0) (X : C.Dv) :
    ((Additive.toMul (divisorCharacter w hw X) : Ωˣ) : Ω) = X.prod fun V n => w V ^ n := rfl

end DivisorProductCharacter
end PadicSections.G.ThetaVarieties

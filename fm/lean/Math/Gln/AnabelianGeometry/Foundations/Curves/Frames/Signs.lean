import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace FrameChangeBilinear

open PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def es (Φ : C.Frm) (V W : C.CurvePlace₂) : Ω := if Φ.lt W V then -1 else 1

def orderDisagreementSign (Φ Φ' : C.Frm) (V W : C.CurvePlace₂) : Ω := if W = V then 1 else if (Φ.lt W V ↔ Φ'.lt W V) then 1 else -1

theorem frameSign_eq_prod (Φ : C.Frm) (Z : C.Dv) (V : C.CurvePlace₂) :
    Cv.sg Φ Z V = ∏ W ∈ Z.support, es Φ V W ^ Z W := by
  unfold Cv.sg es
  rw [Finset.sum_filter]
  induction Z.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]
    split_ifs <;> simp

theorem elementarySign_changeOfFrame (Φ Φ' : C.Frm) (V W : C.CurvePlace₂) : es Φ' V W = es Φ V W * orderDisagreementSign Φ Φ' V W := by
  have := Φ.strictTotalOrder
  have := Φ'.strictTotalOrder
  unfold es orderDisagreementSign
  by_cases hW : W = V
  · subst hW
    simp [irrefl]
  · rw [if_neg hW]
    by_cases h1 : Φ.lt W V <;> by_cases h2 : Φ'.lt W V <;> simp [h1, h2]

theorem sg_change_of_frame (Φ Φ' : C.Frm) (Z : C.Dv) (V : C.CurvePlace₂) :
    Cv.sg Φ' Z V = Cv.sg Φ Z V * ∏ W ∈ Z.support, orderDisagreementSign Φ Φ' V W ^ Z W := by
  rw [frameSign_eq_prod, frameSign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun W _ => ?_
  rw [elementarySign_changeOfFrame Φ Φ', mul_zpow]

theorem lt_swap_iff (Φ : C.Frm) {V W : C.CurvePlace₂} (h : W ≠ V) : Φ.lt V W ↔ ¬ Φ.lt W V := by
  have := Φ.strictTotalOrder
  constructor
  · intro h1 h2; exact asymm h1 h2
  · intro h1
    rcases trichotomous_of Φ.lt W V with h2 | h2 | h2
    · exact absurd h2 h1
    · exact absurd h2 h
    · exact h2

theorem frameSwapSign_symm (Φ Φ' : C.Frm) (V W : C.CurvePlace₂) : orderDisagreementSign Φ Φ' V W = orderDisagreementSign Φ Φ' W V := by
  unfold orderDisagreementSign
  by_cases h : W = V
  · subst h; rfl
  · have h' : V ≠ W := fun e => h e.symm
    rw [if_neg h, if_neg h', lt_swap_iff Φ h, lt_swap_iff Φ' h]
    by_cases h1 : Φ.lt W V <;> by_cases h2 : Φ'.lt W V <;> simp [h1, h2]

theorem frameSwapSign_ne_zero (Φ Φ' : C.Frm) (V W : C.CurvePlace₂) : orderDisagreementSign Φ Φ' V W ≠ 0 := by
  unfold orderDisagreementSign; split_ifs <;> norm_num

def bu (Φ Φ' : C.Frm) (w : C.CurvePlace₂ → Ωˣ) (V W : C.CurvePlace₂) : Ωˣ :=
  if W = V then w V else Units.mk0 (orderDisagreementSign Φ Φ' V W) (frameSwapSign_ne_zero Φ Φ' V W)

theorem bu_comm (Φ Φ' : C.Frm) (w : C.CurvePlace₂ → Ωˣ) (V W : C.CurvePlace₂) : bu Φ Φ' w V W = bu Φ Φ' w W V := by
  unfold bu
  by_cases h : W = V
  · subst h; rfl
  · have h' : V ≠ W := fun e => h e.symm
    rw [if_neg h, if_neg h']
    ext
    simp only [Units.val_mk0]
    exact frameSwapSign_symm Φ Φ' V W

theorem coe_prod_bu_zpow (Φ Φ' : C.Frm) (w : C.CurvePlace₂ → Ωˣ) (Z : C.Dv) (V : C.CurvePlace₂) :
    ((Z.prod fun W n => bu Φ Φ' w V W ^ n : Ωˣ) : Ω) =
      (w V : Ω) ^ Z V * ∏ W ∈ Z.support, orderDisagreementSign Φ Φ' V W ^ Z W := by
  have e1 : ∀ W, ((bu Φ Φ' w V W ^ Z W : Ωˣ) : Ω) =
      (if W = V then (w V : Ω) ^ Z W else 1) * orderDisagreementSign Φ Φ' V W ^ Z W := by
    intro W
    rw [Units.val_zpow_eq_zpow_val]
    unfold bu
    by_cases h : W = V
    · subst h; simp [orderDisagreementSign]
    · rw [if_neg h, if_neg h, Units.val_mk0, one_mul]
  unfold Finsupp.prod
  rw [Units.coe_prod]
  simp_rw [e1]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
  split_ifs with hV
  · rfl
  · rw [Finsupp.notMem_support_iff.1 hV, zpow_zero]

end FrameChangeBilinear
end PadicSections.G.ThetaVarieties

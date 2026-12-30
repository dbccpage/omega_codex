import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.GenericPlace

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots B

section uniq
variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem isDivOf_unique₆ (hu : ∀ V : HPlace K E, ∃ t : E, IsUnif V t) {f : E} {D D' : HDiv K E}
    (hD : IsDivOf K E f D) (hD' : IsDivOf K E f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have h := (hD V t ht).symm.trans (hD' V t ht)
  have hp := valuation_pos_of_isUnif₂ V ht
  exact le_antisymm ((zpow_le_zpow_iff_right_of_lt_one₀ hp ht.1).1 h.symm.le)
    ((zpow_le_zpow_iff_right_of_lt_one₀ hp ht.1).1 h.le)

theorem isDivOf_inv₈ {f : E} {D : HDiv K E} (hD : IsDivOf K E f D) : IsDivOf K E f⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_functionDivisor_of_exists_isDivOf (hdiv : ∀ f : E, f ≠ 0 → ∃ D : HDiv K E, IsDivOf K E f D) {f : E} (hf : f ≠ 0) :
    IsDivOf K E f (dvF K f) := by
  have h := hdiv f hf
  unfold dvF
  rw [dif_pos h]
  exact h.choose_spec

end uniq

variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem divisor_algebraMap_eq_mapDomain [IsAlgClosed k] [IsAlgClosed κ] (hF : IsConstantCompositum k L κ F)
    (up : HPlace k L → HPlace κ F) (hup : ∀ x, (up x).1.comap (algebraMap L F) = x.1)
    (f : L) (hf : f ≠ 0) : dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f) := by
  letI := compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_constants_compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_functionField_compositeConstantAlgebra hF
  have hM := isModel_of_isConstantCompositum hF
  have bL := PadicSections.V.CBaseT_base k L hF.1
  have bF := PadicSections.V.CBaseT_base κ F hF.2.1
  have he : ∀ x, UltralimitFunctionField.Over x (up x) := hup
  have hDf := isDivOf_functionDivisor_of_exists_isDivOf bL.2.2.1 hf
  have hf' : algebraMap L F f ≠ 0 := (map_ne_zero _).2 hf
  have key : IsDivOf κ F (algebraMap L F f) (Finsupp.mapDomain up (dvF k f)) := by
    intro V t ht
    have h1 : InL (-(dvF k f)) f := inL_of_ge hDf (fun W => by simp)
    have h2 : InL (dvF k f) f⁻¹ := inL_of_ge (isDivOf_inv₈ hDf) (fun W => by simp)
    have g1 := inL_mapDomain_algebraMap hM up he _ f h1 V t ht
    have g2 := inL_mapDomain_algebraMap hM up he _ f⁻¹ h2 V t ht
    have hneg : Finsupp.mapDomain up (-(dvF k f)) = -Finsupp.mapDomain up (dvF k f) := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← Finsupp.mapDomain_add, neg_add_cancel, Finsupp.mapDomain_zero]
    rw [hneg, Finsupp.neg_apply, neg_neg] at g1
    rw [map_inv₀, map_inv₀] at g2
    have hp := valuation_pos_of_isUnif₂ V ht
    have g2' : V.1.valuation t ^ (Finsupp.mapDomain up (dvF k f) V) ≤ V.1.valuation (algebraMap L F f) := by
      have hv : 0 < V.1.valuation (algebraMap L F f) := by
        rw [zero_lt_iff]; exact (map_ne_zero _).2 hf'
      rw [zpow_neg] at g2
      exact (inv_le_inv₀ hv (zpow_pos hp _)).1 g2
    exact le_antisymm g1 g2'
  exact isDivOf_unique₆ bF.2.1 (isDivOf_functionDivisor_of_exists_isDivOf bF.2.2.1 hf') key

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

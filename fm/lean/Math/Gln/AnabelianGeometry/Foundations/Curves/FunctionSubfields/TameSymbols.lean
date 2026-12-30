import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B V Classical

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def divisorOfFunctionOrZero (f : L) : HDiv k L :=
  if h : ∃ D : HDiv k L, IsDivOf k L f D then Classical.choose h else 0

theorem divisorOfFunctionOrZero_spec {f : L} (h : ∃ D : HDiv k L, IsDivOf k L f D) :
    IsDivOf k L f (divisorOfFunctionOrZero f) := by
  unfold divisorOfFunctionOrZero; rw [dif_pos h]; exact Classical.choose_spec h

theorem divisorOfFunctionOrZero_eq (hu : ∀ V : HPlace k L, ∃ t : L, IsUnif V t) {f : L} {D : HDiv k L}
    (h : IsDivOf k L f D) : divisorOfFunctionOrZero f = D :=
  ResidueValueDivisor.div_unique hu (divisorOfFunctionOrZero_spec ⟨D, h⟩) h

theorem isDivOf_mul_add₁₂ {f g : L} {D E : HDiv k L} (hf : IsDivOf k L f D)
    (hg : IsDivOf k L g E) : IsDivOf k L (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv_neg₈ {f : L} {D : HDiv k L} (hf : IsDivOf k L f D) :
    IsDivOf k L f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_zpow_smul₂ {f : L} {D : HDiv k L} (hf : IsDivOf k L f D) (n : ℤ) :
    IsDivOf k L (f ^ n) (n • D) := fun V t ht => by
  rw [map_zpow₀, hf V t ht, Finsupp.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]

theorem valuation_algebraMap_eq_one_at_place (V : HPlace k L) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k L c) = 1 := by
  have h1 : V.1.valuation (algebraMap k L c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k L c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap k L c) * V.1.valuation (algebraMap k L c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  by_contra hlt
  rw [not_le] at hlt
  have := lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem isDivOf_algebraMap_zero₄ {c : k} (hc : c ≠ 0) : IsDivOf k L (algebraMap k L c) 0 :=
  fun V t _ => by rw [valuation_algebraMap_eq_one_at_place V hc]; simp

end G
end PadicSections

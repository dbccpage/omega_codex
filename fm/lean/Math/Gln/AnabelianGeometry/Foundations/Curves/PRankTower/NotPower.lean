import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas

namespace PadicSections
namespace G
open PadicSections.B

theorem not_exists_pow_eq_of_not_dvd_divisor {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) {l : ℕ} (hl : l.Prime) {f : F} {Df : HDiv k F} (hD : IsDivOf k F f Df)
    (hV : ∃ V, ¬ (l : ℤ) ∣ Df V) : ¬ ∃ c : F, c ^ l = f := by
  rintro ⟨c, rfl⟩
  obtain ⟨-, hU, hDv, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨V, hV⟩ := hV
  by_cases hc : c = 0
  · subst hc
    obtain ⟨t, ht⟩ := hU V
    have e := hD V t ht
    rw [zero_pow hl.ne_zero, map_zero] at e
    exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) e.symm
  · obtain ⟨Dc, hDc⟩ := hDv c hc
    have e := PadicSections.V.CPDesc_div_unique hU hD (PadicSections.O.isDivOf_pow_nsmul₁₁ hDc l)
    apply hV
    rw [e, Finsupp.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _

end G
end PadicSections

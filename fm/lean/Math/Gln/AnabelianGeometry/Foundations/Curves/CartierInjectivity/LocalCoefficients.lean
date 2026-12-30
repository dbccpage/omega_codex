import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem BOrdRegOutA_coef {ω dt : KaehlerDifferential k F} {h h' : F} (hdt : dt ≠ 0)
    (e1 : ω = h • dt) (e2 : ω = h' • dt) : h = h' := by
  have : (h - h') • dt = 0 := by rw [sub_smul, ← e1, ← e2, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hdt)

theorem BOrdRegOutA_chg (hDI : DerivIntegralOfIntegralOn k F) (hDt : DUniformizerNeZeroOn k F) {V : HPlace k F}
    {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    ∃ c : F, dd (k := k) t = c • dd (k := k) t' ∧ V.1.valuation c = 1 := by
  obtain ⟨c, hc, hcv⟩ := hDI V t' ht' t ht.1.le
  obtain ⟨c', hc', hc'v⟩ := hDI V t ht t' ht'.1.le
  refine ⟨c, hc, ?_⟩
  have e : dd (k := k) t = (c * c') • dd (k := k) t := by rw [mul_smul, ← hc', ← hc]
  have h1 : c * c' = 1 := (BOrdRegOutA_coef (hDt V t ht) (one_smul F _).symm e).symm
  have h2 : V.1.valuation c * V.1.valuation c' = 1 := by rw [← map_mul, h1, map_one]
  refine le_antisymm hcv ?_
  calc (1 : V.1.ValueGroup) = V.1.valuation c * V.1.valuation c' := h2.symm
    _ ≤ V.1.valuation c * 1 := by gcongr
    _ = V.1.valuation c := mul_one _

theorem valuation_eq_of_isUnif₇ {V : HPlace k F} {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

end
end G
end PadicSections

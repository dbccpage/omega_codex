import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.FiniteFibres
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem functionFieldImperfect_of_base (h : PadicSections.V.CurveBasicProperties.{u}) : FunctionFieldImperfect.{u} := by
  intro q k F _ _ _ _ _ hq hF
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have hr : Module.finrank F (KaehlerDifferential k F) = 1 := (h k F hF).2.2.2.2.2.2
  by_contra hc
  push Not at hc
  have hD : ∀ x : F, KaehlerDifferential.D k F x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := hc x
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F q, zero_smul]
  have htop : (⊤ : Submodule F (KaehlerDifferential k F)) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation k F, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    exact hD x
  have e := finrank_top F (KaehlerDifferential k F)
  rw [htop, finrank_bot] at e
  omega

end O
end PadicSections

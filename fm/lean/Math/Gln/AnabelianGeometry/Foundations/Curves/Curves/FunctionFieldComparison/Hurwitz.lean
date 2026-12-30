import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FunctionFieldComparison.Divisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FunctionFieldComparison.CurveStructure
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FunctionFieldComparison.CanonicalDivisor

namespace PadicSections
namespace K
namespace FunctionFieldComparison

open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

def HurwitzFormulaCharZero : Prop := ∀ (k F F' : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  [Algebra.IsSeparable F F'], B.IsFunField k F → B.IsFunField k F' → ∀ g g' : ℕ, B.IsGenus k F g →
    B.IsGenus k F' g' → ∀ e : B.HPlace k F' → ℕ,
    (∀ V' : B.HPlace k F', ∃ V : B.HPlace k F, PadicSections.V.LiesOverWithRamificationIndex V' V (e V')) →
    (∀ V' : B.HPlace k F', ((e V' : ℕ) : k) ≠ 0) →
    2 * (g' : ℤ) - 2 = (Module.finrank F F' : ℤ) * (2 * (g : ℤ) - 2) +
      ∑ᶠ V' : B.HPlace k F', ((e V' : ℤ) - 1)

theorem hurwitz_formula_charZero (hB : PadicSections.V.CurveBasicProperties.{0}) : HurwitzFormulaCharZero := by
  intro k F F' _ _ _ _ _ _ _ _ _ _ _ h h' g g' hg hg' e hram _
  have hd := hasDiscreteRationalPlaces_of_isAlgClosed hB h
  have hd' := hasDiscreteRationalPlaces_of_isAlgClosed hB h'
  let _ := RatFuncAlgebra₃ k F h
  have _ := ratFuncAlgebra_finiteDimensional k F h
  have _ := ratFuncAlgebra_isScalarTower k F h
  let _ := RatFuncAlgebra₃ k F' h'
  have _ := ratFuncAlgebra_finiteDimensional k F' h'
  have _ := ratFuncAlgebra_isScalarTower k F' h'
  have hgen := genus_eq_of_isGenus hd hg
  have hgen' := genus_eq_of_isGenus hd' hg'
  have key : ∀ (V' : Place k F') (V : Place k F) (t : F), V'.1.comap (algebraMap F F') = V.1 →
      IsUnif V t → (e V' : ℤ) = ord V' (algebraMap F F' t) := by
    intro V' V t hc ht
    obtain ⟨V0, hr⟩ := hram V'
    have hV : V0 = V := Subtype.ext (hr.1.symm.trans hc)
    subst hV
    obtain ⟨t', ht'⟩ := exists_isUnif_thm V'
    have e1 := hr.2 t t' ⟨ht.2.1, ht.2.2⟩ ⟨ht'.2.1, ht'.2.2⟩
    have ht0 : algebraMap F F' t ≠ 0 := (map_ne_zero _).2 ht.1
    have e2 := ((w63_Ord k F').1 V' t' _ ht' ht0).1
    rw [e2, ← zpow_natCast] at e1
    exact (zpow_right_injective₀ (place_uniformizer_valuation_pos ht') ht'.2.1.ne e1).symm
  have hr := (riemannHurwitzFormula_holds₄ k F F' (fun V' => (e V' : ℤ)) key).2
  rw [← hgen, ← hgen']
  exact hr

end FunctionFieldComparison
end K
end PadicSections

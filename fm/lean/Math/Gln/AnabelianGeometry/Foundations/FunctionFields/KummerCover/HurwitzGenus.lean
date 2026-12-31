import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.UnramifiedStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace H

open PadicSections.B

theorem isGenus_unique₁₂ {K F : Type} [Field K] [Field F] [Algebra K F] {g g' : ℤ}
    (h : IsGenus K F g) (h' : IsGenus K F g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have h1 := (h.1 D').2
  have h2 := (h'.1 D).2
  omega

def HurwitzUnramifiedKummerAlgClosed : Prop :=
  ∀ (k F F' : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F]
    [Algebra F F'] [Algebra k F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (g : ℤ) (n : ℕ) (f : F) (y : F'), IsGenus k F g → 0 < n →
      y ^ n = algebraMap F F' f → IntermediateField.adjoin F {y} = ⊤ →
      Module.finrank F F' = n → OrderDivisibleEverywhere (K := k) n f →
      IsGenus k F' ((n : ℤ) * (g - 1) + 1)

theorem hurwitzUnramifiedKummerAlgClosed_of (hurwitzStatement : PadicSections.V.HurwitzUnramified.{0}) (hB : PadicSections.V.CurveBasicProperties.{0})
    (hU : KummerCoverUnramifiedAlgClosed) : HurwitzUnramifiedKummerAlgClosed := by
  intro k F F' _ _ _ _ _ _ _ _ _ hF hF' g n f y hg hn hy hadj hfin hdiv
  have : FiniteDimensional F F' := Module.finite_of_finrank_pos (by omega)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsSeparable F F' := inferInstance
  obtain ⟨g0, hg0⟩ := (hB k F hF).1
  obtain ⟨g1, hg1⟩ := (hB k F' hF').1
  have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e := hurwitzStatement k F F' hF hF' g0 g1 hg0 hg1 (hU k F F' hF hF' n f y hn hn0 hy hadj hfin hdiv)
  have hgg : g = (g0 : ℤ) := isGenus_unique₁₂ hg hg0
  rw [hfin] at e
  have : ((g1 : ℕ) : ℤ) = (n : ℤ) * (g - 1) + 1 := by rw [hgg]; linarith
  rw [← this]
  exact hg1

end H
end PadicSections

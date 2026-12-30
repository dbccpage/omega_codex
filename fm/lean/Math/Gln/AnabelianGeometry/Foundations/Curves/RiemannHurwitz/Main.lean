import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.SeparableCase
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.InseparableCase

namespace PadicSections.G.Mv

open PadicSections.B

theorem functionFieldRiemannHurwitz_holds : FunctionFieldRiemannHurwitz := by
  intro k F E _ _ _ _ _ hk hF hE a g g' hg hg' h1
  letI : Algebra F E := a.toRingHom.toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  have : FiniteDimensional F E := PadicSections.G.FunctionFieldMapFinite.fin_of hF hE
  obtain ⟨q, hq⟩ := ExpChar.exists k
  rcases hq with hq0 | ⟨hqp⟩
  ·
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have : Algebra.IsSeparable F E := inferInstance
    have hs := SeparableRiemannHurwitzBound.sep k F E hF hE g g' hg hg'
    rw [Field.finSepDegree_eq_finrank_of_isSeparable]
    have e2 : ((Module.finrank F E : ℕ) : ℤ) * (2 * (g : ℤ) - 2) =
      2 * (((Module.finrank F E : ℕ) : ℤ) * ((g : ℤ) - 1)) := by ring
    linarith
  ·
    have : Fact q.Prime := ⟨hqp⟩
    obtain ⟨hSF, hSg⟩ := SeparableClosureGenus.isGenus_separableClosure (k := k) (F := F) (E := E) q hF hE g' hg'
    have hs := SeparableRiemannHurwitzBound.sep k F (separableClosure F E) hF hSF g g' hg hSg
    have hdeg : Field.finSepDegree F E = Module.finrank F (separableClosure F E) := by
      have h := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic F (separableClosure F E) E
      rw [Field.finSepDegree_eq_finrank_of_isSeparable F (separableClosure F E),
        IsPurelyInseparable.finSepDegree_eq_one (separableClosure F E) E, mul_one] at h
      exact h.symm
    rw [hdeg]
    have e2 : ((Module.finrank F (separableClosure F E) : ℕ) : ℤ) * (2 * (g : ℤ) - 2) =
      2 * (((Module.finrank F (separableClosure F E) : ℕ) : ℤ) * ((g : ℤ) - 1)) := by ring
    linarith

end PadicSections.G.Mv

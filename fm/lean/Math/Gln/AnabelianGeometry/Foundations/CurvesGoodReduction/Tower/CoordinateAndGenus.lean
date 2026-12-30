import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Presentation

noncomputable section

namespace PadicSections
namespace V

def ConstantExtFiniteOverRatFunc : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∃ (_ : Algebra (RatFunc (AlgebraicClosure L)) F)
      (_ : FiniteDimensional (RatFunc (AlgebraicClosure L)) F),
      IsScalarTower (AlgebraicClosure L) (RatFunc (AlgebraicClosure L)) F

def GenusInvariantUnderConstantExt : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ g : ℤ, B.IsGenus L FL g → B.IsGenus (AlgebraicClosure L) F g

def GenusEqDimRegularForms : Prop :=
  ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F],
    ∀ g : ℕ, B.IsGenus k F (g : ℤ) → AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F = g

theorem TowPresCo_main (hX : ConstantExtFiniteOverRatFunc) (hE : GenusInvariantUnderConstantExt)
    (hC : GenusEqDimRegularForms) : ConstantExtCoordinateAndGenus := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT g hg
  obtain ⟨i1, i2, i3⟩ := hX L FL F E hT
  exact ⟨i1, i2, i3, hC (AlgebraicClosure L) F g (hE L FL F E hT g hg)⟩

end V
end PadicSections

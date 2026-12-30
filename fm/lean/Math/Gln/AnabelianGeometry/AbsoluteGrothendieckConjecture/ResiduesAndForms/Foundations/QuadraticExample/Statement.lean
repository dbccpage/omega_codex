import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveResiduesStatements

namespace AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample

open MvPolynomial

noncomputable section

def existsIrrationalVisiblePoints : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K →
    ∃ (HH : Type) (_ : Field HH) (_ : Algebra (GaussCompletion K 2) HH)
      (_ : FiniteDimensional (GaussCompletion K 2) HH) (_ : IsGalois (GaussCompletion K 2) HH)
      (D' : Fin (2 + 1) → Derivation ℤ HH HH) (u : Fin 2 → Fin (2 + 1) → HH) (M : Fin 2 → HH)
      (x : Fin 4 → Fin (2 + 1) → K),
      isHyperplaneMomentData K 2 HH D' u M x ∧
      ∀ y, u y 1 ∉ Set.range fun f : MvRationalFunctionField K 2 => algebraMap (GaussCompletion K 2) HH (toGaussCompletion K 2 f)

def irrationalVisiblePointsWitness : Prop :=
  existsIrrationalVisiblePoints

end

end AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample

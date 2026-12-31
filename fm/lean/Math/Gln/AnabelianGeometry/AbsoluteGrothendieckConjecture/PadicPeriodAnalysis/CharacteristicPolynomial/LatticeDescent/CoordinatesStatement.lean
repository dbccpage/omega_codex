import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

def coordinatesIntegralInBasis : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (n m : ℕ) (w : Fin m → (Fin n → R)),
    LinearIndependent K (fun j i => algebraMap R K (w j i)) →
    ∀ (E : Matrix (Fin m) (Fin m) R), IsUnit E.det →
    ∀ (B : Matrix (Fin m) (Fin m) K) (c : Matrix (Fin m) (Fin m) R),
      (∀ j, ∑ k, B k j • (fun l => algebraMap R K ((∑ i, E i k • w i) l)) =
        fun l => algebraMap R K ((∑ i, c i j • w i) l)) →
      ∃ B' : Matrix (Fin m) (Fin m) R, B = B'.map (algebraMap R K)

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

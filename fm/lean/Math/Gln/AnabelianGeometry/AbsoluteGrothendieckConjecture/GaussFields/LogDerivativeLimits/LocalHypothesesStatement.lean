import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

def logDerivationsBoundedCommuting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (D : Fin S.g → CC → CC), isLogDerivations S D →
      (∀ j, ∀ a ∈ S.FF, ‖S.de ^ 3 * D j a‖ ≤ ‖a‖) ∧
      (∀ j l, ∀ a ∈ S.FF, D j (D l a) = D l (D j a)) ∧
      S.de ≠ 0 ∧ IsClosed (S.FF : Set CC)

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end

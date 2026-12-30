import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def CuspInertiaLifting : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L),
      (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      (∀ (P : HPlace A F) (Q : HPlace (IsLocalRing.ResidueField O) L),
        P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q) →
      O.comap (algebraMap L A) = z.1 →
    ∀ (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (R : TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io) (W' : towerPlace k L A l (insert z S)),
      twOverSet k L S _ W'.1 →
      ∃ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantPlacesOver k L A F S) _ W.1 ∧
        (twStab W).map R.red.toMulEquiv.toMonoidHom = twStab W'

end G
end PadicSections

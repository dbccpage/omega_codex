import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushingCusps.LiftingStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def CuspReductionOfTowerHyp : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), twTowHyp k L A l S → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L),
      (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      (∀ (P : HPlace A F) (Q : HPlace (IsLocalRing.ResidueField O) L),
        P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q) →
      O.comap (algebraMap L A) = z.1 →
    ∀ (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (R : TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io) (W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S)),
      twOverSet A F (ConstantPlacesOver k L A F S) _ W.1 →
      ∃ W' : towerPlace k L A l (insert z S), twOverSet k L S _ W'.1 ∧
        (twStab W).map R.red.toMulEquiv.toMonoidHom = twStab W'

def CuspInertiaLiftingOfTowerHyp : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), twTowHyp k L A l S → z ∉ S →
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

theorem cuspReductionOfTowerHyp_of_cuspInertiaReduction (h : CuspInertiaReduction) : CuspReductionOfTowerHyp := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAl hl hl0 S z hT hz O _ G hG hR hO io hio R W hW
  exact h k L A F AA l hB hAA hAl hl hl0 S z hT.2.2.2.2.2.2.2.1 hz O G hG hR hO io hio R W hW

theorem inertiaCuspFromGenericOfTowerHyp_of_genericPlace (h : CuspInertiaLifting) : CuspInertiaLiftingOfTowerHyp := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAl hl hl0 S z hT hz O _ G hG hR hO io hio R W hW
  exact h k L A F AA l hB hAA hAl hl hl0 S z hT.2.2.2.2.2.2.2.1 hz O G hG hR hO io hio R W hW

end G
end PadicSections

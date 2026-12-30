import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.BaseDatum

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def ConstantPlaceUnique : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F →
    ∀ (V : HPlace k L) (P Q : HPlace A F), P.1.comap (algebraMap L F) = V.1 →
      Q.1.comap (algebraMap L F) = V.1 → P = Q

def GenericPlaceUnique : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F →
    ∀ P Q : HPlace A F,
      (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1) →
      (∀ a : L, Q.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1) → P = Q

theorem constantGenericPlacesUnique_of_both (ha : ConstantPlaceUnique) (hb : GenericPlaceUnique) : ConstantGenericPlacesUnique := by
  intro k L A F _ _ _ _ _ _ _ _ _ _ h
  exact ⟨ha k L A F h, hb k L A F h⟩

end G
end PadicSections

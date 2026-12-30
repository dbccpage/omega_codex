import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def BaseReductionDatum : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F],
    IsBaseChangeFunctionField k L A F → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L],
      O.comap (algebraMap L A) = z.1 →
      (∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      ∀ G : GoodRed A O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
        ∃ R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S), R.Gr = G

def TowerReductionOfBase : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L],
      O.comap (algebraMap L A) = z.1 →
      (∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      ∀ G : GoodRed A O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      ∀ R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S), R.Gr = G →
        ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
          (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
          Nonempty (TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io)

theorem towerReduction_of_base_and_tower (hB : BaseReductionDatum) (hT : TowerReductionOfBase) : TowerReductionExists := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hb hAA halg hl hl0 S z hS hz O _ hO hc G hG io hio
  obtain ⟨R, hR⟩ := hB k L A F hb S z hS hz O hO hc G hG
  exact hT k L A F AA l hb hAA halg hl hl0 S z hS hz O hO hc G hG R hR io hio

end G
end PadicSections

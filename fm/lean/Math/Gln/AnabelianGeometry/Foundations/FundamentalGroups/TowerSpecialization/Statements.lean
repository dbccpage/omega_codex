import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open PadicSections.B PadicSections.V
def TowerValuationUniqueExtension : Prop := ∀ (l : ℕ) (k F A Fb Ab : Type) [Field k] [Field F] [Field A] [Field Fb] [Field Ab] [Algebra k F]
    [Algebra F A] (O : ValuationSubring k) [Algebra (IsLocalRing.ResidueField O) Fb] [Algebra Fb Ab]
    (S : Set (HPlace k F)) (R : GoodReductionWithPlaces k O F Fb S), IsClosedEquicharRankOneValuedField k O → PadicSections.G.twBase k F A l → PadicSections.G.twBase (IsLocalRing.ResidueField O) Fb Ab l →
  ∃ V : ValuationSubring (twT k F A l S),
    ∀ V' : ValuationSubring (twT k F A l S), V'.comap (algebraMap F _) = R.Gr.A ↔ V' = V
def TowerResidueMapSurjective : Prop := ∀ (l : ℕ) (k F A Fb Ab : Type) [Field k] [Field F] [Field A] [Field Fb] [Field Ab] [Algebra k F]
    [Algebra F A] (O : ValuationSubring k) [Algebra (IsLocalRing.ResidueField O) Fb] [Algebra Fb Ab]
    (S : Set (HPlace k F)) (R : GoodReductionWithPlaces k O F Fb S), IsClosedEquicharRankOneValuedField k O → PadicSections.G.twBase k F A l → PadicSections.G.twBase (IsLocalRing.ResidueField O) Fb Ab l →
  ∀ V : ValuationSubring (twT k F A l S),
    (∀ V' : ValuationSubring (twT k F A l S), V'.comap (algebraMap F _) = R.Gr.A ↔ V' = V) →
  ∃ r : V →+* twT (IsLocalRing.ResidueField O) Fb Ab l R.redSet, Function.Surjective r ∧
    (∀ b : V, r b = 0 ↔ V.valuation (b : twT k F A l S) < 1) ∧
    ∀ (a : F) (b : V), (b : twT k F A l S) = algebraMap F _ a → r b = algebraMap Fb _ (R.Gr.red a)
def TowerGaloisGroupResidueIso : Prop := ∀ (l : ℕ) (k F A Fb Ab : Type) [Field k] [Field F] [Field A] [Field Fb] [Field Ab] [Algebra k F]
    [Algebra F A] (O : ValuationSubring k) [Algebra (IsLocalRing.ResidueField O) Fb] [Algebra Fb Ab]
    (S : Set (HPlace k F)) (R : GoodReductionWithPlaces k O F Fb S), IsClosedEquicharRankOneValuedField k O → PadicSections.G.twBase k F A l → PadicSections.G.twBase (IsLocalRing.ResidueField O) Fb Ab l →
  ∀ V : ValuationSubring (twT k F A l S),
    (∀ V' : ValuationSubring (twT k F A l S), V'.comap (algebraMap F _) = R.Gr.A ↔ V' = V) →
  ∀ r : V →+* twT (IsLocalRing.ResidueField O) Fb Ab l R.redSet, Function.Surjective r →
    (∀ b : V, r b = 0 ↔ V.valuation (b : twT k F A l S) < 1) →
    (∀ (a : F) (b : V), (b : twT k F A l S) = algebraMap F _ a → r b = algebraMap Fb _ (R.Gr.red a)) →
  ∃ red : PadicSections.G.towerGaloisGroup₂ k F A l S ≃ₜ* PadicSections.G.towerGaloisGroup₂ (IsLocalRing.ResidueField O) Fb Ab l R.redSet,
    ∀ (τ : PadicSections.G.towerGaloisGroup₂ k F A l S) (b b' : V), (b' : twT k F A l S) = τ b → r b' = red τ (r b)
end PadicSections.G.FunctionFieldLanglands

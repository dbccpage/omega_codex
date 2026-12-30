import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def Api_Persist3 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (E' F' : Type u) [Field E'] [Field F'] [Algebra E E'] [Algebra E F'] [Algebra E' F']
    [Algebra F F'] [IsScalarTower E E' F'] [IsScalarTower E F F'] (O' : ValuationSubring E'),
    PerfectField E → PerfectField (IsLocalRing.ResidueField O) → IsConstantFieldExtension E F E' F' →
    (∀ c : O', ∃ p : Polynomial O, p.Monic ∧
      O'.valuation (p.eval₂ ((algebraMap E E').comp (algebraMap O E)) (c : E')) < 1) →
    (∀ c : E, algebraMap E E' c ∈ O' ↔ c ∈ O) → ∀ G : GoodRed E O F Fb, G.NoDefect →
    ∃ (Fb' : Type u) (_ : Field Fb') (_ : Algebra (IsLocalRing.ResidueField O') Fb')
      (G' : GoodRed E' O' F' Fb') (ι : Fb →+* Fb'), G'.NoDefect ∧
      IntermediateField.adjoin (IsLocalRing.ResidueField O') (Set.range ι) = ⊤ ∧
      (∀ f : F, algebraMap F F' f ∈ G'.A ↔ f ∈ G.A) ∧
      (∀ f : F, f ∈ G.A → G'.red (algebraMap F F' f) = ι (G.red f)) ∧
      (∀ B : ValuationSubring F', (∀ f : F, algebraMap F F' f ∈ B ↔ f ∈ G.A) →
        (∀ c : E', algebraMap E' F' c ∈ B ↔ c ∈ O') → B = G'.A) ∧
      ∀ (V : HPlace E F) (V' : HPlace E' F') (W : HPlace (IsLocalRing.ResidueField O) Fb)
        (W' : HPlace (IsLocalRing.ResidueField O') Fb'), V.deg = 1 →
        V'.1.comap (algebraMap F F') = V.1 → G.RedAt V W → G'.RedAt V' W' → W'.1.comap ι = W.1

def Api_Kummer3 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (F' : Type u) [Field F'] [Algebra E F'] [Algebra F F'] [IsScalarTower E F F'] (N : ℕ),
    PerfectField (IsLocalRing.ResidueField O) → PerfectField E →
    (N : IsLocalRing.ResidueField O) ≠ 0 → ∀ (G : GoodRed E O F Fb), G.NoDefect →
    ∀ (c : PadicSections.O.CycCov (k := E) (F := F) N F'), c.f ∈ G.A → G.A.valuation c.f = 1 →
    IsFunField E F' →
    ∃ (Fb' : Type u) (_ : Field Fb') (_ : Algebra (IsLocalRing.ResidueField O) Fb')
      (G' : GoodRed E O F' Fb') (ι : Fb →+* Fb'), G'.NoDefect ∧
      c.y ∈ G'.A ∧ IntermediateField.adjoin ι.fieldRange {G'.red c.y} = ⊤ ∧
      Module.finrank ι.fieldRange Fb' = N ∧
      (∀ f : F, algebraMap F F' f ∈ G'.A ↔ f ∈ G.A) ∧
      (∀ f : F, f ∈ G.A → G'.red (algebraMap F F' f) = ι (G.red f)) ∧
      (∀ B : ValuationSubring F', (∀ f : F, algebraMap F F' f ∈ B ↔ f ∈ G.A) → B = G'.A) ∧
      ∀ (V : HPlace E F) (V' : HPlace E F') (W : HPlace (IsLocalRing.ResidueField O) Fb)
        (W' : HPlace (IsLocalRing.ResidueField O) Fb'), V.deg = 1 →
        V'.1.comap (algebraMap F F') = V.1 → G.RedAt V W → G'.RedAt V' W' → W'.1.comap ι = W.1

end V
end PadicSections

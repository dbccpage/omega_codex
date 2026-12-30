import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def GoodRed.NoDefect {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F]
    [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) : Prop :=
  ∃ x : F, x ∈ G.A ∧ Transcendental (IsLocalRing.ResidueField O) (G.red x) ∧
    0 < Module.finrank (IntermediateField.adjoin E ({x} : Set F)) F ∧
    Module.finrank (IntermediateField.adjoin E ({x} : Set F)) F =
      Module.finrank
        (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb)) Fb

def Api_RedPlace2 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → ∀ G : GoodRed E O F Fb, G.NoDefect → G.DegreeOnePlaceReductionUnique

def Api_RedUnit2 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (f : F) (D : HDiv E F), f ∈ G.A → G.A.valuation f = 1 → IsDivOf E F f D →
    (∀ V ∈ D.support, V.deg = 1) →
    IsDivOf (IsLocalRing.ResidueField O) Fb (G.red f) (G.redDiv2 h D)

def Api_RedDiv02 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique), AllDegOne E F →
    ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb

def ReductionKeepsPrincipal₂ : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique),
    AllDegOne E F → ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb

def Api_TorsInj2 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (N : ℕ), (N : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ x ∈ Pic0Tors E F N, G.pic0Red2 h hd hp x = 0 → x = 0

def Api_TorsSurj2 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (N : ℕ), (N : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ y ∈ Pic0Tors (IsLocalRing.ResidueField O) Fb N,
      ∃ x ∈ Pic0Tors E F N, G.pic0Red2 h hd hp x = y

def Api_LiftL2 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (D : HDiv E F), (∀ V ∈ D.support, V.deg = 1) →
    (∀ f ∈ LSp D, f ∈ G.A → G.red f ∈ LSp (G.redDiv2 h D)) ∧
    (Module.finrank E (LSp D) = Module.finrank (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D)) →
      ∀ fb ∈ LSp (G.redDiv2 h D), ∃ f ∈ LSp D, f ∈ G.A ∧ G.red f = fb)

def IntegralFormsReduceAndLift : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (D : HDiv E F), (∀ V ∈ D.support, V.deg = 1) →
    (∀ ω ∈ PadicSections.O.BoundedPoleForms E F D, ∀ ωb, G.FormRedTo ω ωb →
      ωb ∈ PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D)) ∧
    (Module.finrank E (PadicSections.O.BoundedPoleForms E F D) =
        Module.finrank (IsLocalRing.ResidueField O) (PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb
          (G.redDiv2 h D)) →
      ∀ ωb ∈ PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D),
        ∃ ω ∈ PadicSections.O.BoundedPoleForms E F D, G.FormRedTo ω ωb)

def OComplete2 {E : Type u} [Field E] (O : ValuationSubring E) : Prop :=
  ∃ π : O, π ≠ 0 ∧ π ∈ IsLocalRing.maximalIdeal O ∧ IsAdicComplete (Ideal.span {π}) O ∧
    (∀ x : O, x ≠ 0 → ∃ n : ℕ, π ^ n ∈ Ideal.span {x}) ∧
    ∀ x : O, x ∈ IsLocalRing.maximalIdeal O → ∃ n : ℕ, x ^ n ∈ Ideal.span {π}

def ResidueDiscExpansionComplete : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → OComplete2 O → ∀ (G : GoodRed E O F Fb)
    (_ : G.NoDefect) (W : HPlace (IsLocalRing.ResidueField O) Fb), W.deg = 1 → ∀ t : F,
    t ∈ G.discRing2 W → IsUnif W (G.red t) → ∃ io : G.discRing2 W →+* PowerSeries O,
    G.IsDiscExp2 W t io

def FormReductionWellDefined₂ : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect)
    (ω : KaehlerDifferential E F) (ωb ωb' : KaehlerDifferential (IsLocalRing.ResidueField O) Fb),
    G.FormRedTo ω ωb → G.FormRedTo ω ωb' → ωb = ωb'

def Api_ResForm2 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F → ∀ (G : GoodRed E O F Fb),
    G.NoDefect → ∀ D ∈ DegreeZeroDivisors E F, ∃ ω : KaehlerDifferential E F, G.IsIntForm ω ∧ HasResDiv ω D

def Api_Persist2 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (E' F' : Type u) [Field E'] [Field F'] [Algebra E E'] [Algebra E F'] [Algebra E' F']
    [Algebra F F'] [IsScalarTower E E' F'] [IsScalarTower E F F'] (O' : ValuationSubring E'),
    PerfectField E → PerfectField (IsLocalRing.ResidueField O) → IsConstExt E F E' F' →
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

def Api_AlmostAll2 : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (F : Type u) [Field F] [Algebra K F],
    IsFunField K F →
    {O : ValuationSubring K | O ≠ ⊤ ∧ ¬ ∃ (Fb : Type u) (_ : Field Fb)
      (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : GoodRed K O F Fb), G.NoDefect}.Finite

def Api_Kummer2 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (F' : Type u) [Field F'] [Algebra E F'] [Algebra F F'] [IsScalarTower E F F'] (N : ℕ),
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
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

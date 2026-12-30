import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ConstantExtensionKummer

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def ClosedRk1 (E : Type u) [Field E] (O : ValuationSubring E) : Prop :=
  IsAlgClosed E ∧ CharZero E ∧ O ≠ ⊤ ∧ IsAlgClosed (IsLocalRing.ResidueField O) ∧
    ∀ x : O, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, y ^ n ∈ Ideal.span {x}

def Api_RedPlace5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ G : GoodRed E O F Fb, G.NoDefect → G.DegreeOnePlaceReductionUnique


def Api_RedUnit5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (f : F) (D : HDiv E F), f ∈ G.A → G.A.valuation f = 1 → IsDivOf E F f D →
    (∀ V ∈ D.support, V.deg = 1) →
    IsDivOf (IsLocalRing.ResidueField O) Fb (G.red f) (G.redDiv2 h D)


def ReductionKeepsPrincipalRankOne : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique),
    AllDegOne E F → ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb


def Api_TorsInj5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (N : ℕ), (N : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ x ∈ Pic0Tors E F N, G.pic0Red2 h hd hp x = 0 → x = 0


def Api_TorsSurj5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (N : ℕ), (N : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ y ∈ Pic0Tors (IsLocalRing.ResidueField O) Fb N,
      ∃ x ∈ Pic0Tors E F N, G.pic0Red2 h hd hp x = y


def Api_LiftL5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (D : HDiv E F), (∀ V ∈ D.support, V.deg = 1) →
    (∀ f ∈ LSp D, f ∈ G.A → G.red f ∈ LSp (G.redDiv2 h D)) ∧
    (Module.finrank E (LSp D) = Module.finrank (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D)) →
      ∀ fb ∈ LSp (G.redDiv2 h D), ∃ f ∈ LSp D, f ∈ G.A ∧ G.red f = fb)


def IntegralFormsReduceAndLiftRankOne : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (D : HDiv E F), (∀ V ∈ D.support, V.deg = 1) →
    (∀ ω ∈ PadicSections.O.BoundedPoleForms E F D, ∀ ωb, G.FormRedTo ω ωb →
      ωb ∈ PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D)) ∧
    (Module.finrank E (PadicSections.O.BoundedPoleForms E F D) =
        Module.finrank (IsLocalRing.ResidueField O) (PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb
          (G.redDiv2 h D)) →
      ∀ ωb ∈ PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D),
        ∃ ω ∈ PadicSections.O.BoundedPoleForms E F D, G.FormRedTo ω ωb)


def FormReductionWellDefinedRankOne : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect)
    (ω : KaehlerDifferential E F) (ωb ωb' : KaehlerDifferential (IsLocalRing.ResidueField O) Fb),
    G.FormRedTo ω ωb → G.FormRedTo ω ωb' → ωb = ωb'


def Api_ResForm5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F → ∀ (G : GoodRed E O F Fb),
    G.NoDefect → ∀ D ∈ DegreeZeroDivisors E F, ∃ ω : KaehlerDifferential E F, G.IsIntForm ω ∧ HasResDiv ω D


def ResidueDiscExpansionRankOne : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O →
    PerfectField (IsLocalRing.ResidueField O) →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (W : HPlace (IsLocalRing.ResidueField O) Fb),
    W.deg = 1 → ∀ t : F, t ∈ G.discRing2 W → IsUnif W (G.red t) →
    ∃ io : G.discRing2 W →+* PowerSeries O, G.IsDiscExp2 W t io ∧
      ∀ (c : O) (hc : algebraMap E F (c : E) ∈ G.discRing2 W),
        io ⟨algebraMap E F (c : E), hc⟩ = PowerSeries.C c


def Api_Persist5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (E' F' : Type u) [Field E'] [Field F'] [Algebra E E'] [Algebra E F'] [Algebra E' F']
    [Algebra F F'] [IsScalarTower E E' F'] [IsScalarTower E F F'] (O' : ValuationSubring E'),
    ClosedRk1 E O → ClosedRk1 E' O' →
    PerfectField (IsLocalRing.ResidueField O) → IsConstantFieldExtension E F E' F' →
    (∀ c : E, algebraMap E E' c ∈ O' ↔ c ∈ O) → ∀ G : GoodRed E O F Fb, G.NoDefect →
    ∃ (Fb' : Type u) (_ : Field Fb') (_ : Algebra (IsLocalRing.ResidueField O') Fb')
      (G' : GoodRed E' O' F' Fb') (ι : Fb →+* Fb'), G'.NoDefect ∧
      IntermediateField.adjoin (IsLocalRing.ResidueField O') (Set.range ι) = ⊤ ∧
      (∀ f : F, algebraMap F F' f ∈ G'.A ↔ f ∈ G.A) ∧
      (∀ f : F, f ∈ G.A → G'.red (algebraMap F F' f) = ι (G.red f)) ∧
      G'.genus = G.genus ∧
      ((∀ c : O', ∃ p : Polynomial O, p.Monic ∧
          O'.valuation (p.eval₂ ((algebraMap E E').comp (algebraMap O E)) (c : E')) < 1) →
        ∀ B : ValuationSubring F', (∀ f : F, algebraMap F F' f ∈ B ↔ f ∈ G.A) →
          (∀ c : E', algebraMap E' F' c ∈ B ↔ c ∈ O') → B = G'.A) ∧
      ∀ (V : HPlace E F) (V' : HPlace E' F') (W : HPlace (IsLocalRing.ResidueField O) Fb)
        (W' : HPlace (IsLocalRing.ResidueField O') Fb'), V.deg = 1 →
        V'.1.comap (algebraMap F F') = V.1 → G.RedAt V W → G'.RedAt V' W' → W'.1.comap ι = W.1


def Api_Kummer5 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (F' : Type u) [Field F'] [Algebra E F'] [Algebra F F'] [IsScalarTower E F F'] (N : ℕ),
    ClosedRk1 E O →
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


def Api_AlmostAll5 : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (FL : Type u) [Field FL] [Algebra L FL]
    (E : Type u) [Field E] [Algebra L E] (F : Type u) [Field F] [Algebra E F] [Algebra FL F],
    IsAlgClosed E → Algebra.IsAlgebraic L E → IsFunField L FL → IsConstantFieldExtension L FL E F →
    (∀ c : L, algebraMap FL F (algebraMap L FL c) = algebraMap E F (algebraMap L E c)) →
    (∃ V : HPlace L FL, V.deg = 1) → ∀ T : Finset FL, (0 : FL) ∉ T →
    ∃ S : Finset ℕ, ∀ O : ValuationSubring E, O ≠ ⊤ →
      ringChar (IsLocalRing.ResidueField O) ∉ S →
      ∃ (Fb : Type u) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField O) Fb)
        (G : GoodRed E O F Fb), G.NoDefect ∧
        (∀ f ∈ T, algebraMap FL F f ∈ G.A ∧ G.A.valuation (algebraMap FL F f) = 1) ∧
        IntermediateField.adjoin (IsLocalRing.ResidueField O)
          (G.red '' (Set.range (algebraMap FL F) ∩ (G.A : Set F))) = ⊤ ∧
        ∀ B : ValuationSubring F, (∀ c : E, algebraMap E F c ∈ B ↔ c ∈ O) →
          (∀ f : FL, algebraMap FL F f ∈ B ↔ algebraMap FL F f ∈ G.A) → B = G.A

end V
end PadicSections

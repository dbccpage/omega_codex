import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

universe u

namespace PadicSections
namespace G

open V B

def ClosedRk1G (E : Type u) [Field E] (O : ValuationSubring E) : Prop :=
  IsAlgClosed E ∧ ringChar E = ringChar (IsLocalRing.ResidueField O) ∧ O ≠ ⊤ ∧
    IsAlgClosed (IsLocalRing.ResidueField O) ∧
    ∀ x : O, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, y ^ n ∈ Ideal.span {x}

def Api_RedPlace5G : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ G : GoodRed E O F Fb, G.NoDefect → G.DegreeOnePlaceReductionUnique

def Api_RedUnit5G : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (f : F) (D : HDiv E F), f ∈ G.A → G.A.valuation f = 1 → IsDivOf E F f D →
    (∀ V ∈ D.support, V.deg = 1) →
    IsDivOf (IsLocalRing.ResidueField O) Fb (G.red f) (G.redDiv2 h D)

def ReductionKeepsPrincipal : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique),
    AllDegOne E F → ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb

def Api_TorsInj5G : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (N : ℕ), (N : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ x ∈ Pic0Tors E F N, G.pic0Red2 h hd hp x = 0 → x = 0

def RiemannRochSpaceReductionEqualChar : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (D : HDiv E F), (∀ V ∈ D.support, V.deg = 1) →
    (∀ f ∈ LSp D, f ∈ G.A → G.red f ∈ LSp (G.redDiv2 h D)) ∧
    (Module.finrank E (LSp D) = Module.finrank (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D)) →
      ∀ fb ∈ LSp (G.redDiv2 h D), ∃ f ∈ LSp D, f ∈ G.A ∧ G.red f = fb)

def Api_Disc5G : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (W : HPlace (IsLocalRing.ResidueField O) Fb),
    W.deg = 1 → ∀ t : F, t ∈ G.discRing2 W → IsUnif W (G.red t) →
    ∃ io : G.discRing2 W →+* PowerSeries O, G.IsDiscExp2 W t io ∧
      ∀ (c : O) (hc : algebraMap E F (c : E) ∈ G.discRing2 W),
        io ⟨algebraMap E F (c : E), hc⟩ = PowerSeries.C c

def Api_Kummer5G : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (F' : Type u) [Field F'] [Algebra E F'] [Algebra F F'] [IsScalarTower E F F'] (N : ℕ),
    ClosedRk1G E O →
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

def DifferentialFormsReduction : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (D : HDiv E F), (∀ V ∈ D.support, V.deg = 1) →
    (∀ ω ∈ PadicSections.O.BoundedPoleForms E F D, ∀ ωb, G.FormRedTo ω ωb →
      ωb ∈ PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D)) ∧
    (Module.finrank E (PadicSections.O.BoundedPoleForms E F D) =
        Module.finrank (IsLocalRing.ResidueField O) (PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb
          (G.redDiv2 h D)) →
      ∀ ωb ∈ PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D),
        ∃ ω ∈ PadicSections.O.BoundedPoleForms E F D, G.FormRedTo ω ωb)

def FormReductionWellDefined : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect)
    (ω : KaehlerDifferential E F) (ωb ωb' : KaehlerDifferential (IsLocalRing.ResidueField O) Fb),
    G.FormRedTo ω ωb → G.FormRedTo ω ωb' → ωb = ωb'

end G
end PadicSections

namespace PadicSections
namespace G

structure F0Leaves : Prop where
  redPlace : Api_RedPlace5G.{0}
  redUnitPrin : Api_RedUnit5G.{0} ∧ ReductionKeepsPrincipal.{0}
  liftL : Api_RedUnit5G.{0} → RiemannRochSpaceReductionEqualChar.{0}
  disc : Api_RedPlace5G.{0} → Api_RedUnit5G.{0} → Api_Disc5G.{0}
  torsInj : Api_RedPlace5G.{0} → Api_RedUnit5G.{0} → RiemannRochSpaceReductionEqualChar.{0} → Api_Disc5G.{0} →
    Api_TorsInj5G.{0}
  kummer : Api_RedPlace5G.{0} → Api_RedUnit5G.{0} → Api_TorsInj5G.{0} → Api_Kummer5G.{0}

def BaseLevelStatement : Prop :=
  Api_RedPlace5G.{0} ∧ Api_RedUnit5G.{0} ∧ ReductionKeepsPrincipal.{0} ∧ RiemannRochSpaceReductionEqualChar.{0} ∧
    Api_Disc5G.{0} ∧ Api_TorsInj5G.{0} ∧ Api_Kummer5G.{0}

theorem F0_main (h : F0Leaves) : BaseLevelStatement := by
  have hP := h.redPlace
  have hU := h.redUnitPrin.1
  have hL := h.liftL hU
  have hD := h.disc hP hU
  have hT := h.torsInj hP hU hL hD
  exact ⟨hP, hU, h.redUnitPrin.2, hL, hD, hT, h.kummer hP hU hT⟩

end G
end PadicSections

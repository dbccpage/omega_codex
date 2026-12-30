import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements

noncomputable section

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

def SeparatingDerivationReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ t : F, t ∈ G.A →
    KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t) ≠ 0 →
    KaehlerDifferential.D E F t ≠ 0 ∧ ∀ f : F, f ∈ G.A → ∃ g : F, g ∈ G.A ∧
      KaehlerDifferential.D E F f = g • KaehlerDifferential.D E F t ∧
      KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red f) =
        G.red g • KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t)

def FormInOfMemFormSpan : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : HDiv k F)
    (ω : KaehlerDifferential k F), ω ∈ PadicSections.O.BoundedPoleForms k F D → PadicSections.O.FormIn D ω

def FormSpaceFiniteDimensional : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ D : HDiv k F, FiniteDimensional k (PadicSections.O.BoundedPoleForms k F D)

def UniformizerDifferentialNeZero : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (W : HPlace k F) (s : F), IsUnif W s → KaehlerDifferential.D k F s ≠ 0

def DivisorReductionFibreSum : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (X : HDiv E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb),
    (∀ (V : HPlace E F) (hV : V.deg = 1), G.redPt2 h V hV = W → 0 ≤ X V) →
    0 ≤ G.redDiv2 h X W

def PlaceReductionSurjective : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (W : HPlace (IsLocalRing.ResidueField O) Fb), ∃ (V : HPlace E F) (hV : V.deg = 1),
      G.redPt2 h V hV = W

def RegularFunctionLiftsToDisc : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (_ : G.DegreeOnePlaceReductionUnique)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) (s : Fb), s ∈ W.1 →
      ∃ t ∈ G.discRing2 W, G.red t = s

def DiscUniformizerOfReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) (V : HPlace E F) (hV : V.deg = 1),
    G.redPt2 h V hV = W → ∀ t ∈ G.discRing2 W, IsUnif W (G.red t) →
      ∃ c : E, IsUnif V (t - algebraMap E F c)

def IntegralFormsReduceInto : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (D : HDiv E F), (∀ V ∈ D.support, V.deg = 1) →
    ∀ ω ∈ PadicSections.O.BoundedPoleForms E F D, ∀ ωb, G.FormRedTo ω ωb →
      ωb ∈ PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D)

def FormReductionSurjectiveOfDimEq : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (D : HDiv E F), (∀ V ∈ D.support, V.deg = 1) →
    Module.finrank E (PadicSections.O.BoundedPoleForms E F D) =
        Module.finrank (IsLocalRing.ResidueField O) (PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb
          (G.redDiv2 h D)) →
      ∀ ωb ∈ PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField O) Fb (G.redDiv2 h D),
        ∃ ω ∈ PadicSections.O.BoundedPoleForms E F D, G.FormRedTo ω ωb

theorem differentialFormsReduction_of_reduceInto_of_surjective (hI : IntegralFormsReduceInto) (hO : FormReductionSurjectiveOfDimEq) : DifferentialFormsReduction.{0} :=
  fun E _ O F _ _ Fb _ _ hC hP G hG h D hD =>
    ⟨hI E O F Fb hC hP G hG h D hD, hO E O F Fb hC hP G hG h D hD⟩

end Z
end G
end PadicSections

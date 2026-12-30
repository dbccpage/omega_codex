import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

def RegularOfMemRiemannRoch : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsFunField K F →
    ∀ (D : HDiv K F) (f : F), f ∈ LSp D → ∀ V : HPlace K F, D V = 0 → f ∈ V.1

def DiscLiftingDivisorExists : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (W : HPlace (IsLocalRing.ResidueField O) Fb) (s : Fb), s ∈ W.1 →
      ∃ D : HDiv E F, (∀ V ∈ D.support, ∃ hV : V.deg = 1, G.redPt2 h V hV ≠ W) ∧
        s ∈ LSp (G.redDiv2 h D) ∧
        Module.finrank E (LSp D) = Module.finrank (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D))

theorem regularFunctionLiftsToDisc_of_liftingDivisor (hL : RiemannRochSpaceReductionEqualChar.{0}) (hD : DiscLiftingDivisorExists) (hR : RegularOfMemRiemannRoch) :
    RegularFunctionLiftsToDisc := by
  intro E _ O F _ _ Fb _ _ hC hP G hG h W s hs
  obtain ⟨D, hDs, hsL, hdim⟩ := hD E O F Fb hC hP G hG h W s hs
  have hsupp : ∀ V ∈ D.support, V.deg = 1 := fun V hV => (hDs V hV).1
  obtain ⟨f, hfL, hfA, hfr⟩ := (hL E O F Fb hC hP G hG h D hsupp).2 hdim s hsL
  refine ⟨f, ?_, hfr⟩
  show f ∈ G.A ∧ G.red f ∈ W.1 ∧ ∀ V : HPlace E F, G.RedAt V W → f ∈ V.1
  refine ⟨hfA, hfr ▸ hs, ?_⟩
  intro V hRV
  by_cases hV : V ∈ D.support
  · exfalso
    obtain ⟨hV1, hne⟩ := hDs V hV
    have h1 : G.RedAt V (G.redPt2 h V hV1) := (h V hV1).1.choose_spec.1
    exact hne ((h V hV1).2 _ _ h1 hRV)
  · exact hR E F G.fun_F D f hfL V (Finsupp.notMem_support_iff.1 hV)

end Z
end G
end PadicSections

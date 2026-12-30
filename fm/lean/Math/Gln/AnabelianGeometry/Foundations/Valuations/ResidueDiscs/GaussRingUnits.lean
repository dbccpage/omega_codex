import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.UniformizerZero

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open PadicSections.B PadicSections.V

theorem isClosedEquicharValuedField_closedRk1G {E : Type} [Field E] {O : ValuationSubring E} (hS : IsClosedEquicharRankOneValuedField E O) :
    ClosedRk1G E O :=
  ⟨hS.1, hS.2.2.2.2, hS.2.1, hS.2.2.1, hS.2.2.2.1⟩

theorem discUnitReductionVanishing_holds : K.DiscUnitReductionVanishing := K.discUnitReductionVanishing_of_reductionOfUnits F0_holds.2.1

theorem gauss_unit_reduction_on_residue_disc {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {S : Set (HPlace E F)} (hS : IsClosedEquicharRankOneValuedField E O) (R : GoodReductionWithPlaces E O F Fb S)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) {u : F} (huA : u ∈ R.Gr.A)
    (huv : R.Gr.A.valuation u = 1) (hreg : ∀ V : HPlace E F, R.Gr.RedAt V W → u ∈ V.1) :
    R.Gr.red u ∈ W.1 ∧ ((∃ V : HPlace E F, R.Gr.RedAt V W ∧ V.1.valuation u < 1) →
      W.1.valuation (R.Gr.red u) < 1) ∧
    (IsUnif W (R.Gr.red u) → ∃ V : HPlace E F, R.Gr.RedAt V W ∧ IsUnif V u ∧
      ∀ V' : HPlace E F, R.Gr.RedAt V' W → V'.1.valuation u < 1 → V' = V) :=
  discUnitReductionVanishing_holds E O F Fb (isClosedEquicharValuedField_closedRk1G hS) R.Gr R.nd R.h W u huA huv hreg

end FrobeniusTraceConstantExtension
end G
end PadicSections

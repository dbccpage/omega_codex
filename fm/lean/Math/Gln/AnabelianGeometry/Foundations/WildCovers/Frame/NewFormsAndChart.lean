import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.FormsAndChart
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.IsotypicLimit

namespace PadicSections
namespace Y

open PadicSections.B

def ChartExistsOverNewFormsForPairing : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F),
    L0Good D → ∀ B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h,
    B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.FormsMatrixIntegralInvertible → B.MatrixEntriesInCyclotomicExtClosure → B.Cls → B.ClsRed →
    PadicSections.K.ClassesLieInEigenpart D B → B.Key → B.TorsionFunctionsFixed D.C →
    (∀ γ : D.C.Γ, D.C.IsIsom γ → B.MatrixEquivariant (D.C.act γ) (D.C.sE γ)) →
    B.DeckActsOnClasses D.C.ta → ChartTiedToCurveExists D.C B.et B.Pe B.tl

theorem formsAndChartExist_of_pairingForms (h1 : PadicSections.K.ExistsFormsClassesInEigenpart) (h2 : ChartExistsOverNewFormsForPairing) : FormsAndChartExist FormsClassesFacts := by
  intro K F _ _ _ _ D hD
  obtain ⟨B, hB1, hB2, hB3, hB4, hB5, hN, hB6, hB7, hB8, hB9⟩ :=
    h1 K F D ⟨hD.1, hD.2.1, hD.2.2.2.1, hD.2.2.2.2.1⟩
  exact ⟨B.et, B.Pe, B.tl, ⟨B, rfl, rfl, rfl, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9⟩,
    h2 K F D hD B hB1 hB2 hB3 hB4 hB5 hN hB6 hB7 hB8 hB9⟩

theorem wildCoverExists_of_chart_and_pairing (h0 : BaseCaseTheorem) (h1 : PadicSections.K.ExistsFormsClassesInEigenpart) (h2 : ChartExistsOverNewFormsForPairing)
    (hE : ChartYieldsIndependentVector) (h36 : ChartFieldsAndPairingExist FormsClassesFacts) : WildCoverExists :=
  Lay_wild_of_layers FormsClassesFacts h0 (formsAndChartExist_of_pairingForms h1 h2) hE h36

end Y
end PadicSections

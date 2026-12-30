import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.Defs

namespace PadicSections
namespace Y

open PadicSections.B

def FormsClassesFacts : Lay_P1Type := fun _ _ C et Pe tl =>
  ∃ B : PadicSections.K.FormsClassesData C.io C.G C.h, B.et = et ∧ B.Pe = Pe ∧ B.tl = tl ∧
    B.Basis C.ta C.l C.ResidueIndexSet C.ζl ∧ B.FormsMatrixIntegralInvertible ∧ B.MatrixEntriesInCyclotomicExtClosure ∧ B.Cls ∧ B.ClsRed ∧ B.Key ∧ B.TorsionFunctionsFixed C ∧
    (∀ γ : C.Γ, C.IsIsom γ → B.MatrixEquivariant (C.act γ) (C.sE γ)) ∧ B.DeckActsOnClasses C.ta

def ChartExistsOverForms : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F),
    L0Good D → ∀ B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h,
    B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.FormsMatrixIntegralInvertible → B.MatrixEntriesInCyclotomicExtClosure → B.Cls → B.ClsRed → B.Key →
    B.TorsionFunctionsFixed D.C → (∀ γ : D.C.Γ, D.C.IsIsom γ → B.MatrixEquivariant (D.C.act γ) (D.C.sE γ)) →
    B.DeckActsOnClasses D.C.ta → ChartTiedToCurveExists D.C B.et B.Pe B.tl

theorem Lay_l12_of (h1 : PadicSections.K.ExistsFormsClassesData) (h2 : ChartExistsOverForms) : FormsAndChartExist FormsClassesFacts := by
  intro K F _ _ _ _ D hD
  obtain ⟨B, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9⟩ :=
    h1 K F D ⟨hD.1, hD.2.1, hD.2.2.2.1, hD.2.2.2.2.1⟩
  exact ⟨B.et, B.Pe, B.tl, ⟨B, rfl, rfl, rfl, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9⟩,
    h2 K F D hD B hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8 hB9⟩

theorem Lay_wild_of_layersK (h0 : BaseCaseTheorem) (h1 : PadicSections.K.ExistsFormsClassesData) (h2 : ChartExistsOverForms)
    (hE : ChartYieldsIndependentVector) (h36 : ChartFieldsAndPairingExist FormsClassesFacts) : WildCoverExists :=
  Lay_wild_of_layers FormsClassesFacts h0 (Lay_l12_of h1 h2) hE h36

end Y
end PadicSections

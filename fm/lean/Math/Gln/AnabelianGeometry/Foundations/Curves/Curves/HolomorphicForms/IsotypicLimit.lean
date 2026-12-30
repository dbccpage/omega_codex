import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.IsotypicClasses

noncomputable section

namespace PadicSections
namespace K

def ExistsFormsClassesInEigenpart : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D →
    ∃ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl ∧ B.FormsMatrixIntegralInvertible ∧ B.MatrixEntriesInCyclotomicExtClosure ∧
      B.Cls ∧ B.ClsRed ∧ ClassesLieInEigenpart D B ∧ B.Key ∧ B.TorsionFunctionsFixed D.C ∧
      (∀ γ : D.C.Γ, D.C.IsIsom γ → B.MatrixEquivariant (D.C.act γ) (D.C.sE γ)) ∧ B.DeckActsOnClasses D.C.ta

def FormsLimitPassageWithEigenpart : Prop :=
  ExistsFormsBasis → ExistsTorsionClassesInEigenpart → FormsClassesFixedDivisors → ExistsLevelVectorInEigenpart → FormsLevelVectorUnique →
    LevelOneVectorsIndependent → LevelVectorEquivarianceInEigenpart → LevelVectorDeckEquivariance → LevelVectorRationalityInEigenpart → ExistsFormsClassesInEigenpart

theorem to_1 (h : ExistsFormsClassesInEigenpart) : ExistsFormsClassesData := by
  intro K F _ _ _ _ D hD
  obtain ⟨B, h1, h2, h3, h4, h5, _, h7, h8, h9, h10⟩ := h K F D hD
  exact ⟨B, h1, h2, h3, h4, h5, h7, h8, h9, h10⟩

theorem existsFormsClassesInEigenpart_of_stages (h1 : ExistsFormsBasis) (h2 : ExistsTorsionClassesInEigenpart) (h3 : FormsClassesFixedDivisors)
    (h4 : ExistsLevelVectorInEigenpart) (h5 : FormsLevelVectorUnique) (h7 : LevelOneVectorsIndependent) (h8 : LevelVectorEquivarianceInEigenpart)
    (h9 : LevelVectorDeckEquivariance) (h10 : LevelVectorRationalityInEigenpart) (hL : FormsLimitPassageWithEigenpart) : ExistsFormsClassesInEigenpart :=
  hL h1 h2 h3 h4 h5 h7 h8 h9 h10

end K
end PadicSections

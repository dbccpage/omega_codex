import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.Statement

noncomputable section

namespace PadicSections
namespace K

def FormsLimitWithoutLevelVectorZero : Prop :=
  ExistsFormsBasis → ExistsCompatibleTorsionClasses → FormsClassesFixedDivisors → FormsExistsIntegralLevelVector → FormsLevelVectorUnique →
    LevelOneVectorsIndependent → LevelVectorSemilinearEquivariance → LevelVectorDeckEquivariance → FormsLevelVectorRationality → ExistsFormsClassesData

theorem existsFormsClassesData_of_withoutHZero (h1 : ExistsFormsBasis) (h2 : ExistsCompatibleTorsionClasses) (h3 : FormsClassesFixedDivisors)
    (h4 : FormsExistsIntegralLevelVector) (h5 : FormsLevelVectorUnique) (h7 : LevelOneVectorsIndependent) (h8 : LevelVectorSemilinearEquivariance)
    (h9 : LevelVectorDeckEquivariance) (h10 : FormsLevelVectorRationality) (hL : FormsLimitWithoutLevelVectorZero) : ExistsFormsClassesData :=
  hL h1 h2 h3 h4 h5 h7 h8 h9 h10

end K
end PadicSections

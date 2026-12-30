import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussFieldDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.PrincipalIdealDomain

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂

theorem tateAlgebraProperties_thm (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ) :
    tateAlgebraProperties C' g :=
  ⟨tateGaussNormBasic_thm, tateGaussNormMul_thm, tateGaussAbsoluteValue_thm, tateDerivBound_thm,
    gaussFieldDerivationExtension_thm, tateVectorFieldBound_thm, tateRestrictionBound_thm, openPolydiscDerivStable_thm⟩

end AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm

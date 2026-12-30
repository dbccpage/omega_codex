import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialLatticeStatement
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialMap

namespace ThetaGeometricPoints

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Five
variable {K F : Fld}

def ExpConjugate : Prop :=
  ∀ (K : Fld) (X : AbVar K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ AdditiveValuedPoints X σ), IsExp t u →
    ∃ v : (Fin (dim X) → ℂ) →+ AdditiveValuedPoints X τ, IsExp t v

end ThetaGeometricPoints

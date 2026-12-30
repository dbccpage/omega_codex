import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

namespace ThetaGeometricPoints

open NumberField IsDedekindDomain Five Height

def Multiplication : Prop :=
  ∀ (K : Fld) (A : AbVar K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := Geo A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := Geo A) n).ker = n ^ (2 * dim A)

end ThetaGeometricPoints

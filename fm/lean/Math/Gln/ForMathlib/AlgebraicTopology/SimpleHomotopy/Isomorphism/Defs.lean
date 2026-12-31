import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Gln.ForMathlib.AlgebraicTopology.SimpleHomotopy.Vertices.Defs

namespace Science.Buildings

variable {ι κ : Type*}

open scoped Classical in
def IsSimplicialIso (X : PreAbstractSimplicialComplex ι) (Y : PreAbstractSimplicialComplex κ)
    (φ : ι → κ) : Prop :=
  Set.InjOn φ (SimpleHomotopy.verts X.faces) ∧ X.map φ = Y

end Science.Buildings

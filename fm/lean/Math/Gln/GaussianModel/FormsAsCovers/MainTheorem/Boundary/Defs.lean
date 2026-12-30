import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic
import Mathlib.Geometry.Convex.Cone.Pointed

namespace FormsAsCovers.Summit.Boundary

def moduli {P : Type} (B : Set (P → ℝ)) : PointedCone ℝ (P → ℝ) := .hull ℝ ((|·|) '' B)

end FormsAsCovers.Summit.Boundary

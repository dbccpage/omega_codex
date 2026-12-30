import Gln.GaussianModel.Arakelov.IntegralModels.MultihomogeneousForms

noncomputable section
namespace Arakelov.Flag
open MvPolynomial GaussianVarieties Statement
variable {X : Factor} {I J : Type} [Fintype I] [Fintype J]

variable (X J) in
abbrev Family := X.points Qbar → Submodule Qbar (J → Qbar)

variable (X J I) in
structure Arrow where
  deg : ℕ
  val : Matrix J I (MvPolynomial X.Var ℤ)
  homogeneous (j i) : (val j i).IsHomogeneous deg

def Arrow.at (M : Arrow X I J) (x : X.points Qbar) : (I → Qbar) →ₗ[Qbar] J → Qbar := valueAt x.1.rep M.val

def IsSub (E : Family X J) (r : ℕ) : Prop :=
  (∀ x, Module.finrank Qbar (E x) = r) ∧ ∃ (I : Type) (_ : Fintype I) (M : Arrow X I J), ∀ x, (M.at x).range = E x

end Arakelov.Flag

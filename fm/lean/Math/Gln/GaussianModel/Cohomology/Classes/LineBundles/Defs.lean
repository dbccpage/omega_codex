import Gln.GaussianModel.Cohomology.Classes.Defs

noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety

def unipotentLog {A : Type*} [Ring A] [Algebra ℝ A] (u : A) : A := -∑ᶠ j : ℕ, (j + 1 : ℝ)⁻¹ • (1 - u) ^ (j + 1)

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R]

@[irreducible] def ClassSpace.chern (g : X.G) : ClassSpace X R →L[ℝ] ClassSpace X R := unipotentLog (ClassSpace.twist g)

def ClassSpace.times (V : X.Mod) : ClassSpace X R →L[ℝ] ClassSpace X R := ClassSpace.lift Rep.IsSheaf fun E => (E.tensor V).cl

end GaussianCohomology

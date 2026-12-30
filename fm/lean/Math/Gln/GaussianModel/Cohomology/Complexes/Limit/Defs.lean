import Gln.GaussianModel.Cohomology.Classes.BaseChange.Main
import Gln.GaussianModel.Cohomology.Complexes.Limit.Space

noncomputable section
namespace GaussianCohomology
open Filter Topology Function RamanujanBound Variety

variable {k ι L : Type} [Field k] {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
  [Ring L] [Algebra k L] [Norm L] [Neumann L] (U : Ultrafilter ι) (π : (∀ i, R i) →ₐ[k] L) {X : Variety k} [X.Projective]

namespace ClassSpace

variable (X) in
def limits : Submodule ℝ ((∀ i, ClassSpace X (R i)) × ClassSpace X L) :=
  .span ℝ ((fun M : X.Rep (∀ i, R i) => (fun i => (M.map (Pi.evalAlgHom k R i)).cl, (M.map π).cl)) '' {M | M.IsSheaf})

def Lim (x : ∀ i, ClassSpace X (R i)) (y : ClassSpace X L) : Prop := ∀ ε > (0 : ℝ), ∃ p ∈ limits π X, ‖y - p.2‖ ≤ ε ∧ ∀ᶠ i in U, ‖x i - p.1 i‖ ≤ ε

end ClassSpace
end GaussianCohomology

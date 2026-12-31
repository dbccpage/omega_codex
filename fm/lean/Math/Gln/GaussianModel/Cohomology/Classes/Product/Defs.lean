import Gln.GaussianModel.Cohomology.Classes.Product.ModuleProduct
import Gln.GaussianModel.Cohomology.Classes.BaseChange.Main

noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety TensorProduct

variable {k : Type} [Field k] {X Y : Variety k} {R S N : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N]
  (P : Pairing k R S N)

def Pairing.both : R ⊗[k] S →ₐ[k] N := Algebra.TensorProduct.lift P.left P.right P.commute

@[simp] theorem Pairing.both_tmul (r : R) (s : S) : P.both (r ⊗ₜ s) = P.left r * P.right s := rfl

def Pairing.product (E : X.Rep R) (F : X.Rep S) : X.Rep N := (E.outer F).map P.both

abbrev Pairing.box (E : X.Rep R) (F : Y.Rep S) : (X.prod Y).Rep N := P.product (E.pull (X.fst Y)) (F.pull (X.snd Y))

namespace ClassSpace
variable [X.Projective] [Y.Projective] [Norm R] [Neumann R] [Norm S] [Neumann S] [Norm N] [Neumann N]

@[irreducible] def box : ClassSpace X R →L[ℝ] ClassSpace Y S →L[ℝ] ClassSpace (X.prod Y) N :=
  Classical.epsilon fun T => ∀ (E : X.Rep R) (F : Y.Rep S), E.IsSheaf → F.IsSheaf → T E.cl F.cl = (P.box E F).cl

def cap (f : Map Y X) [f.Linear] : ClassSpace X R →L[ℝ] ClassSpace Y S →L[ℝ] ClassSpace Y N :=
  (ContinuousLinearMap.compL ℝ (ClassSpace Y S) (ClassSpace (X.prod Y) N) (ClassSpace Y N) (pull (f.pair (.id Y)))).comp (box P)

theorem cap_def (f : Map Y X) [f.Linear] (x : ClassSpace X R) (y : ClassSpace Y S) : cap P f x y = pull (f.pair (.id Y)) (box P x y) := rfl

end ClassSpace
end GaussianCohomology

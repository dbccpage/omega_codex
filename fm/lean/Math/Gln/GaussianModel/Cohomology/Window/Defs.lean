import Gln.GaussianModel.Cohomology.Window.GradedPart
import Gln.GaussianModel.Cohomology.Classes.Defs

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function TensorProduct Filter
variable {k : Type} [Field k] {X Y : Variety k} {B B' : Type} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

structure FormMatrixWithCoefficients.Fine (u : FormMatrixWithCoefficients X B) (d : Test B) (β : Bases X) (g : X.G) : Prop where
  resolved : d.Resolved k (u.part β g)
  good ⦃Λ : Type⦄ [Ring Λ] [Algebra k Λ] ⦃V : WindowAlgebraModule k Λ B⦄ : d.Regular V → (u.rep V).Good g

def FormMatrixWithCoefficients.IsKernel (u : FormMatrixWithCoefficients X B) (d : Test B) : Prop := ∃ β h, X.Polarises h ∧ X.Generated h ∧ ∀ g, ∀ᶠ n : ℕ in atTop, u.Fine d β (g + n • h)

variable (X B) in
structure Window where
  test : Test B
  terms : Type
  [fintype : Fintype terms]
  weight : terms → ℤ
  twist : terms → X.G
  kernel : terms → FormMatrixWithCoefficients X B
  isKernel (j) : (kernel j).IsKernel test

namespace Window
attribute [instance] fintype
variable (W : Window X B) {S : Type} [Ring S] [Algebra k S]

structure Regular (ρ : B →ₐ[k] S) (t : S) : Prop where
  commute (b) : Commute t (ρ b)
  out : W.test.Regular (.ideal ρ t commute)

variable [X.Projective] [Norm S] [Neumann S]

def clMod (V : WindowAlgebraModule k S B) : ClassSpace X S := ∑ j, W.weight j • ClassSpace.twist (W.twist j) ((W.kernel j).rep V).cl

open Classical in
@[irreducible] def cl (ρ : B →ₐ[k] S) (t : S) : ClassSpace X S := if h : ∀ b, Commute t (ρ b) then W.clMod (.ideal ρ t h) else 0

theorem cl_def {ρ : B →ₐ[k] S} {t : S} (h : ∀ b, Commute t (ρ b)) : W.cl ρ t = W.clMod (.ideal ρ t h) := by simp [cl, h]

end Window
end GaussianCohomology

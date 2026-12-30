import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.StepChange
import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.Defs

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

structure Light (b H : ℝ) (A : L.SubspaceFlag) : Prop where
  few : A.HasFiniteBoundedLaw b
  sloped : A.In (P.Sloped 1)
  ht_le (t) : ht (A t) ≤ H

def onFibre (w : ℕ) (A : L.SubspaceFlag) : L.SubspaceFlag := A.through (P.Γ w)

def Meets (A B : L.SubspaceFlag) (κ H : ℝ) : Prop := ∀ ⦃w : ℕ⦄ ⦃ψ : Z → ℝ⦄, IsOpenProfile ψ → 0 < mass ψ → mass ψ + 1 ≤ w →
  pair (A.map (jet (P.K w ψ))) ((onFibre P w B).map (jet (P.K w ψ))) ∈ Icc κ (κ + H / mass ψ)

end FiniteCoverTheory.Generic

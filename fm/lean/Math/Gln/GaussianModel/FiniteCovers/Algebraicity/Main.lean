import Gln.GaussianModel.FiniteCovers.Algebraicity.Existence.ReductionToPolynomials
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.SquareLaws
import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Main
import Gln.GaussianModel.FiniteCovers.Entropy.Existence

namespace FiniteCoverTheory
open GaussianFoundations

theorem Stage.existence {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z) : S.Existence := by
  have := S.ground.large; have := S.ground.readings
  obtain ⟨Γ, -⟩ := Entropy.exists_gauss (Ext.id L) (C := Entropy.allConstants₂ L) (fun _ _ _ n => n) Set.countable_empty
  refine S.existence_of_roots fun G _ _ K Q => ?_
  obtain ⟨_, Q, scaling, seesaw⟩ := Q.exists_surface
  exact (Systems.laws Γ Q scaling seesaw (DivisibilityMarkings.Fan.hasFans S Γ K)).hasRoots

instance finiteCovers : FiniteCovers := ⟨Stage.existence⟩

end FiniteCoverTheory

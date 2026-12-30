import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.SchwartzFunctions.FiniteModuleStatement
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.SchwartzImage
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

theorem finiteCoeffSchwartz_holds : ArtinAllFieldsProofs.P3_11.FiniteCoeffSchwartz := by
  unfold ArtinAllFieldsProofs.P3_11.FiniteCoeffSchwartz
  intro G _ _ _ _ p _ O V M _ _ _ _ _ _ N J Jm J0 t σ hJm hJ0 lam v ell h hM l F hF
  exact ArtinAllFieldsLemmas.ProjectionSchwartzTorsion.e_mem_finite p N J Jm J0 t σ hJm hJ0 lam v ell h l F hF

end ArtinAllFieldsProofs.P3_11
end

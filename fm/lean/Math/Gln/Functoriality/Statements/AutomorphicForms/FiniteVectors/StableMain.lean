import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Stable
namespace AutomorphicRepComparison
theorem u1 : U1 := fun _ _ _ _ _ π => ⟨FiniteVectorStability.coe_fin π, FiniteVectorStability.isAdelicLieCompactSubmodule_finiteVectors π, FiniteVectorStability.fin_ne π,
  fun _ h => FiniteVectorStability.mem_fin_iff π h, FiniteVectorStability.tw_eq π⟩
end AutomorphicRepComparison

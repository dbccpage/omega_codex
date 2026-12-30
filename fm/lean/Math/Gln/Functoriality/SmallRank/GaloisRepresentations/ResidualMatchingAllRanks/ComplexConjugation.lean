import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.Statement

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DworkFamily.ResidualMatchingAllRanks

theorem exists_conj : ∃ s : G, PolarisedDeformation.GreenbergWilesCohomology.Conj s := by
  let φ : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra Qb ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun q => (φ.commutes q).symm
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  refine ⟨c.restrictNormal Qb, φ.toRingHom, fun x => ?_⟩
  exact c.restrictNormal_commutes Qb x

end DworkFamily.ResidualMatchingAllRanks

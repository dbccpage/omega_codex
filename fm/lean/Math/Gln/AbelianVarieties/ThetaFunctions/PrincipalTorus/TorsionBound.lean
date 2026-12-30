import Gln.AbelianVarieties.ThetaFunctions.Exponential.AbelianVariety
import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.CharacterLemmas
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

open Five ThetaGeometricPoints AnalyticThetaSeries.K ThetaAlgebraization Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M L : Fld} [NumberField K] [NumberField M] [NumberField L] {A : AbVar K} {e : Qb →+* ℂ}
  {ε : ℚ → Qb} {g l : ℕ} {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)}

theorem torsion_finite_and_ncard_le {N g : ℕ} (N0 : N ≠ 0) : {y : RationalVectorPair (Fin g) ⧸ ThetaAlgebraization.IntegralVectors₂ (Fin g) | N • y = 0}.Finite ∧
    {y : RationalVectorPair (Fin g) ⧸ ThetaAlgebraization.IntegralVectors₂ (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : RationalVectorPair (Fin g) ⧸ ThetaAlgebraization.IntegralVectors₂ (Fin g) | N • y = 0} ⊆
      Set.range fun b : ThetaIndex (Fin g) N => (pq b : RationalVectorPair (Fin g) ⧸ ThetaAlgebraization.IntegralVectors₂ (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := CharacterLemmas.exists_sub_pq_mem_integralVectors2 N0 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end ThetaUniformization.UniformizationLemmas

end

import Gln.AbelianVarieties.ThetaFunctions.Assembly.Homomorphisms
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinear
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.LinearCoordinates
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Defs
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinearHom
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.SymplecticExtension

namespace ConjugateThetaModels

open Five TorusPolarisation ThetaAlgebraization AnalyticThetaSeries.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : Fld} [NumberField M]
  {E : ℚ → Qb} {θ : RationalVectorPair n → Qb} {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ ThetaAlgebraization.IntegralVectors₂ n)} {θ' : RationalVectorPair n' → Qb}
  {Φ' : Gal M →* AddMonoid.End (RationalVectorPair n' ⧸ ThetaAlgebraization.IntegralVectors₂ n')} {e : Qb →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

def Cmt (Ω : Matrix n n ℂ) (y : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n) : Prop :=
  ∀ φ : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n, Lin Ω φ → Commute φ y

section
omit [DecidableEq n] [DecidableEq n']

end

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → RationalVectorPair n →ₗ[ℚ] RationalVectorPair n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → RationalVectorPair n' →ₗ[ℚ] RationalVectorPair n'}

theorem RationalLinearCommutant.cmt (h : RationalLinearCommutant Ω P J j) (l) : Cmt Ω (j l) := fun _ k =>
  LinearMap.ext ((h.lin h).1 k l)

theorem exists_den (y : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n') : ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ n, N • y a ∈ ThetaAlgebraization.IntegralVectors₂ n' := by
  obtain ⟨-, b, -, hb⟩ := exists_compatible_real_rat_bases (n := n)
  choose m m0 hm using fun i => WAll.exists_den (y (b i))
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ => m0 i, fun a ha => ?_⟩
  rw [← b.sum_repr a, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := hb a ha i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hz, map_smul, Int.cast_smul_eq_zsmul, smul_comm, hc, mul_comm, mul_smul]
  exact zsmul_mem (nsmul_mem (hm i) _) _

theorem lin_of_commute_commutant (h : InSiegelHalfSpace₂ Ω) {φ : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n} (k : ∀ y, Cmt Ω y → Commute φ y) : Lin Ω φ := by
  obtain ⟨P, J, j, t⟩ := exists_rationalLinearCommutant h
  exact (t.lin t).2 fun l => LinearMap.congr_fun (k _ (t.cmt l)).eq

end ConjugateThetaModels

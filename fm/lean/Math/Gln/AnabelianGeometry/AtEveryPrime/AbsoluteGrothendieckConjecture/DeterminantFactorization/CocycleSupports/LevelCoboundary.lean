import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.LevelCoboundary
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.LevelCharacters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.OffLinesVanishing

namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem shapiro_exists_levelCoeff_sub_coboundary_eq_zero_off_lines_atEveryPrime (hp2 : 2 ≤ p) (hEV : GroupRingEvaluationRulesAtEveryPrime p) (hSW : SenWeightRulesAtEveryPrime p) (hWa : HomWeightExistsUniqueAtEveryPrime p) (hPU : GroupRingSubstitutionRules p)
    {h n : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {x : Fin n → Fin h → ℤ_[p]} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h} {φ : Fin n → ℂ_[p] → ℂ_[p]}
    (hA : Act p H a) (hx : Cusps p H a x) (hν : IsAugmentationAddCocycle p H a ν) (hW : HasCocycleWeights p ν (cuspWeightSum p x φ)) (m : ℕ) :
    ∃ μ : padicIntMvPowerSeries p h, constantCoeff μ = 0 ∧
      ∀ σ ∈ H, ∀ y, ¬ liesOnVectorLines m x y → levelCoeff₂ m (ν σ - (push p (a σ) μ - μ)) y = 0 := by
  have hinvH : ∀ σ ∈ H, a σ * a σ⁻¹ = 1 ∧ a σ⁻¹ * a σ = 1 := fun σ hσ => by
    constructor
    · rw [← hA.2.2.1 σ⁻¹ (H.inv_mem hσ) σ hσ, inv_mul_cancel, hA.2.1]
    · rw [← hA.2.2.1 σ hσ σ⁻¹ (H.inv_mem hσ), mul_inv_cancel, hA.2.1]
  have hone : ∀ y : Fin h → ZMod (p ^ m), y ᵥ* matrixModPow m (a 1) = y := fun y => by
    rw [hA.2.1, matrixModPow_one, Matrix.vecMul_one]
  have hmul : ∀ σ ∈ H, ∀ τ ∈ H, ∀ y : Fin h → ZMod (p ^ m),
      y ᵥ* matrixModPow m (a (σ * τ)) = (y ᵥ* matrixModPow m (a τ)) ᵥ* matrixModPow m (a σ) := fun σ hσ τ hτ y => by
    rw [hA.2.2.1 σ hσ τ hτ, matrixModPow_mul, Matrix.vecMul_vecMul]
  have hline : ∀ σ ∈ H, ∀ y, liesOnVectorLines m x y → liesOnVectorLines m x (y ᵥ* matrixModPow m (a σ)) :=
    fun σ hσ y ⟨c, j, e⟩ => ⟨c, j * PadicInt.toZModPow m (inertiaCyclotomicCharVal p σ), by
      rw [e]; exact smul_vectorModPow_vecMul m x (a σ) _ (fun c => hx.2 σ hσ c) j c⟩
  have hS : ∀ σ ∈ H, ∀ y ∈ {y | ¬ liesOnVectorLines m x y}, y ᵥ* matrixModPow m (a σ) ∈ {y | ¬ liesOnVectorLines m x y} :=
    fun σ hσ y hy hL => by
      apply hy
      have e := hline σ⁻¹ (H.inv_mem hσ) _ hL
      rwa [← hmul _ (H.inv_mem hσ) _ hσ, inv_mul_cancel, hone] at e
  have hC : ∀ σ ∈ H, ∀ τ ∈ H, ∀ y, levelCoeff₂ m (ν (σ * τ)) y =
      levelCoeff₂ m (ν σ) y + levelCoeff₂ m (ν τ) (y ᵥ* matrixModPow m (a σ⁻¹)) := fun σ hσ τ hτ y => by
    rw [hν.2.2 σ hσ τ hτ, levelCoeff_add_atEveryPrime hEV,
      levelCoeff_push_atEveryPrime hEV (a σ) (a σ⁻¹) (hinvH σ hσ).1 (hinvH σ hσ).2]
    rfl
  obtain ⟨μ0, hμ0⟩ := shapiro_exists_coboundary_permutation_module H (levelCongruenceSubgroup hA m) (fun s _ => exists_pos_pow_mem_of_isOpen_inertia _ (isOpen_congruenceSubgroup_level hA m) s)
    (fun σ y => y ᵥ* matrixModPow m (a σ)) hone (fun σ hσ τ hτ y => hmul σ hσ τ hτ y) _ hS
    (fun σ => levelCoeff₂ m (ν σ)) hC (fun g hg y hy => coeff_cocycle_eq_zero_of_not_liesOnVectorLines_atEveryPrime hp2 hEV hSW hWa hA hν hW m y hy g hg)
  set P : padicIntMvPowerSeries p h := ∑ b, C (μ0 b) * grp p (fun i => (((b i).val : ℕ) : ℤ_[p])) with hPdef
  have hP : levelCoeff₂ m P = μ0 := levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => by
    obtain ⟨E, hE, hEC, -⟩ := ((hEV h).2.2 m ξ hξ).1
    rw [hPdef, ← hE, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, hEC, hE, ev_grp_atEveryPrime hEV hξ]
    have e : (fun i => PadicInt.toZModPow m ((((b i).val : ℕ) : ℤ_[p]))) = b :=
      funext fun i => by rw [map_natCast, ZMod.natCast_zmod_val]
    rw [e]
  have hpushC : ∀ σ, ∀ r : ℤ_[p], push p (a σ) (C r) = C r := fun σ r => by
    have e1 : (C r : padicIntMvPowerSeries p h) = r • 1 := by rw [MvPowerSeries.smul_eq_C_mul, mul_one]
    rw [e1, AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_smul_of_rules hPU, AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_apply_one_of_rules hPU]
  refine ⟨P - C (constantCoeff P), by simp, fun σ hσ y hy => ?_⟩
  have e2 : push p (a σ) (P - C (constantCoeff P)) - (P - C (constantCoeff P)) = push p (a σ) P - P := by
    rw [AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.push_sub_of_rules hPU, hpushC]
    abel
  rw [e2, levelCoeff_sub_atEveryPrime hEV, levelCoeff_sub_atEveryPrime hEV, levelCoeff_push_atEveryPrime hEV (a σ) (a σ⁻¹) (hinvH σ hσ).1 (hinvH σ hσ).2, hP]
  have e3 := hμ0 σ hσ y hy
  simp only [Pi.sub_apply]
  rw [e3]
  ring

end

end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports

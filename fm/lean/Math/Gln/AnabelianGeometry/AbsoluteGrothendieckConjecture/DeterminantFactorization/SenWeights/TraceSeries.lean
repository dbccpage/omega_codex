import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.TraceOnPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.CyclotomicCharacter

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top MvPowerSeries
  Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_isPrimitiveRoot_prime_pow₂ (n : ℕ) : ∃ ζ0 : ℂ_[p], IsPrimitiveRoot ζ0 (p ^ n) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ n)
  exact ⟨_, hζ.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective⟩

theorem finsupp_fin_one_eq_zero {M : Fin 1 →₀ ℕ} (h : M 0 = 0) : M = 0 := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  exact h

theorem finsupp_fin_one_eq_single_iff {M : Fin 1 →₀ ℕ} : M = Finsupp.single 0 1 ↔ M 0 = 1 := by
  constructor
  · rintro rfl
    simp
  · intro h
    refine Finsupp.ext fun i => ?_
    fin_cases i
    simpa using h

theorem small_prim (hEV : GroupRingEvaluationRules p) {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ∈ primitiveRoots (p ^ n) ℂ_[p])
    (i : ℕ) : ‖ζ ^ p ^ i - 1‖ < 1 := by
  refine norm_rootOfUnity_sub_one_lt_one₂ hEV (n := n) ?_
  rw [← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_of_mem_primitiveRoots hζ).pow_eq_one, one_pow]

theorem traceFunctional_eq_tsum (hEV : GroupRingEvaluationRules p) {n : ℕ} (m : padicIntMvPowerSeries p 1) :
    ∑ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], ζ * (ζ - 1)⁻¹ *
        ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * ev p ![ζ ^ p ^ i] m =
      ∑' M : Fin 1 →₀ ℕ, (rankOneBaseCp p).ι (coeff M m) * traceFunctionalOnPower p n (M 0) := by
  have hsum : ∀ x : ℂ_[p], ‖x‖ < 1 →
      Summable (fun M : Fin 1 →₀ ℕ => (rankOneBaseCp p).ι (coeff M m) * x ^ (M 0)) := by
    intro x hx
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg x) hx).comp_injective finsupp_fin_one_apply_injective) fun M => ?_
    rw [norm_mul, norm_pow, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
    exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)
  simp only [eval_one_variable_eq_tsum]
  symm
  calc ∑' M : Fin 1 →₀ ℕ, (rankOneBaseCp p).ι (coeff M m) * traceFunctionalOnPower p n (M 0)
      = ∑' M : Fin 1 →₀ ℕ, ∑ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], ∑ i ∈ Finset.range n,
          ζ * (ζ - 1)⁻¹ * (((p : ℂ_[p]) ^ i)⁻¹ *
            ((rankOneBaseCp p).ι (coeff M m) * (ζ ^ p ^ i - 1) ^ (M 0))) := by
        refine tsum_congr fun M => ?_
        unfold traceFunctionalOnPower
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], ∑ i ∈ Finset.range n, ∑' M : Fin 1 →₀ ℕ,
          ζ * (ζ - 1)⁻¹ * (((p : ℂ_[p]) ^ i)⁻¹ *
            ((rankOneBaseCp p).ι (coeff M m) * (ζ ^ p ^ i - 1) ^ (M 0))) := by
        rw [Summable.tsum_finsetSum fun ζ hζ => summable_sum fun i _ =>
          ((hsum _ (small_prim hEV hζ i)).mul_left _).mul_left _]
        refine Finset.sum_congr rfl fun ζ hζ => ?_
        exact Summable.tsum_finsetSum fun i _ =>
          ((hsum _ (small_prim hEV hζ i)).mul_left _).mul_left _
    _ = _ := by
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tsum_mul_left, tsum_mul_left]

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights

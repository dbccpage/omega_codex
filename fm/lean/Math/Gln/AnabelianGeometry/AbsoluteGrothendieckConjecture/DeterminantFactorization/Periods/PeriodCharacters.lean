import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.PeriodCharacterStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Periods.CyclotomicUnitExpansionKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.MagnusHomomorphismBound
namespace AbsoluteGrothendieck.DeterminantFactorization.PeriodAssociativity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ltb_of (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p) : LubinTatePeriodCharactersSeriesForm p := by
  intro hp hLT n ζ hn hζ
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let j := algebraMap (PadicAlgCl p) ℂ_[p]
  have down : ∀ z : ℂ_[p], IsPrimitiveRoot z (p ^ n) → ∃ z0, j z0 = z ∧ IsPrimitiveRoot z0 (p ^ n) := fun z hz => by
    obtain ⟨z1, h1⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ n)
    obtain ⟨i, -, hi⟩ := (h1.map_of_injective j.injective).eq_pow_of_pow_eq_one hz.pow_eq_one
    rw [← map_pow] at hi
    exact ⟨_, hi, (IsPrimitiveRoot.map_iff_of_injective j.injective).1 (hi ▸ hz)⟩
  obtain ⟨ζ0, rfl, h0⟩ := down ζ hζ
  obtain ⟨c, hc, hE1, hm, hΩ⟩ := hLT n ζ0 hn h0
  have st : ∀ σ : padicInertiaSubgroup p, σ • j ζ0 = j ζ0 ↔ (σ : padicAbsGaloisGroup p) ζ0 = ζ0 := fun σ => by
    rw [show σ • j ζ0 = j ((σ : padicAbsGaloisGroup p) ζ0) from padicAbsGalois_smul_coe _ _]
    exact j.injective.eq_iff
  choose e a ha using fun σ => exists_eq_sum_primitiveRoot_sub_one_pow hn h0 (hE1 σ).1 (hE1 σ).2
  have val : ∀ (g : padicAbsGaloisGroup p) σ, ev p ![j (g ζ0)] (∑ i ∈ Finset.range (e σ), C (a σ i) * X 0 ^ i) = j (g (c σ)) :=
    fun g σ => by
      obtain ⟨E, hE1, hE2, hE3⟩ := ((hE 1).2.2 n ![j (g ζ0)] fun i => by
        fin_cases i
        show j (g ζ0) ^ p ^ n = 1
        rw [← map_pow, ← map_pow, h0.pow_eq_one, map_one, map_one]).1
      rw [← hE1, ha σ, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_pow, hE2, hE3, map_sub, map_one, AlgEquiv.commutes]
      rfl
  have nj : ∀ x, ‖j x‖ = ‖x‖ := fun x => by 
    show ‖algebraMap (PadicAlgCl p) ℂ_[p] x‖ = _
    rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]
  refine ⟨fun σ => ∑ i ∈ Finset.range (e σ), C (a σ i) * X 0 ^ i, fun σ _ => ?_, fun ζ' hζ' => ?_⟩
  · have h1 := ((hE 1).2.2 n ![j ((1 : padicAbsGaloisGroup p) ζ0)] fun i => by
      fin_cases i
      exact hζ.pow_eq_one).2.2.2.1 (∑ i ∈ Finset.range (e σ), C (a σ i) * X 0 ^ i)
    rw [val] at h1
    rw [MvPowerSeries.isUnit_iff_constantCoeff, PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => ?_)
    have h2 := IsUltrametricDist.norm_add_le_max (j ((1 : padicAbsGaloisGroup p) (c σ)) - padicIntToComplexPadic p (constantCoeff
      (∑ i ∈ Finset.range (e σ), C (a σ i) * X 0 ^ i : padicIntMvPowerSeries p 1))) (padicIntToComplexPadic p (constantCoeff
      (∑ i ∈ Finset.range (e σ), C (a σ i) * X 0 ^ i : padicIntMvPowerSeries p 1)))
    rw [sub_add_cancel, nj, AlgEquiv.one_apply, (hE1 σ).2, AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic] at h2
    exact absurd h2 (not_le.2 (max_lt h1 hlt))
  · obtain ⟨ζ1, rfl, h1⟩ := down ζ' hζ'
    obtain ⟨g, rfl⟩ := exists_galois_map_primitiveRoot hn h0 h1
    obtain ⟨Ω, hΩ0, hΩ1⟩ := hΩ g
    obtain ⟨H, hH, hH'⟩ := (hS hp).2.2.2.2.2.2.1 n 0
    have fx : ∀ σ ∈ H, (σ : padicAbsGaloisGroup p) ζ0 = ζ0 := fun σ hσ => (st σ).1 ((hH' σ hσ).2.2 _ hζ.pow_eq_one)
    simp only [val, st]
    refine ⟨((AddMonoidHomClass.isometry_of_norm j nj).continuous.comp
      (isometry_bar g).continuous).comp_continuousOn hc, fun σ τ hσ hτ => by rw [hm σ τ hσ hτ, map_mul, map_mul],
      fun h => ?_, fun h => ?_⟩
    · have := (hS hp).2.2.2.2.2.2.2 (fun σ => j (g (c σ))) 1 Ω H hH hΩ0 fun σ hσ => by
        rw [hΩ1 σ (fx σ hσ), if_pos (j.injective h)]
        have u : cyclotomicCharPow p σ 1 * padicIntToComplexPadic p (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
          rw [cyclotomicCharPow, zpow_one, padicIntToComplexPadic, ← map_mul, Units.mul_inv, map_one]
        linear_combination (-(j (g (c σ)) * Ω)) * u
      simpa using this
    · have := (hS hp).2.2.2.2.2.2.2 (fun σ => j (g (c σ))) 0 Ω H hH hΩ0 fun σ hσ => by
        rw [hΩ1 σ (fx σ hσ), if_neg fun h' => h (congrArg j h')]
        simp [cyclotomicCharPow, j]
      simpa using this
end
end AbsoluteGrothendieck.DeterminantFactorization.PeriodAssociativity

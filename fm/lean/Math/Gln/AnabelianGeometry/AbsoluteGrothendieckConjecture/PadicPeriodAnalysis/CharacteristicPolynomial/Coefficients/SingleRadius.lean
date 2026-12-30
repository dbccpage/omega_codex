import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.PositiveDimension

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

noncomputable section

theorem zero_var {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C']
    {ρ : Fin 0 → ℝ} [Fact (∀ i, 0 < ρ i)] (x : tateGaussField C' 0 ρ) :
    ∃ q : polyradiusTateAlgebra C' 0 ρ, algebraMap _ (tateGaussField C' 0 ρ) q = x := by
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' 0 ρ) x
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
  have hC : ∀ w : polyradiusTateAlgebra C' 0 ρ, (w : MvPowerSeries (Fin 0) C') =
      MvPowerSeries.C (constantCoeff (w : MvPowerSeries (Fin 0) C')) := by
    intro w
    ext I
    have : I = 0 := Subsingleton.elim _ _
    subst this
    simp
  set c := constantCoeff (v : MvPowerSeries (Fin 0) C')
  have hc : c ≠ 0 := by
    intro h0
    apply hv0
    ext1
    rw [hC v]
    show MvPowerSeries.C c = _
    rw [h0, map_zero]
    rfl
  have hvi : v * tateConst ρ c⁻¹ = 1 := by
    ext1
    show (v : MvPowerSeries (Fin 0) C') * MvPowerSeries.C c⁻¹ = 1
    rw [hC v, ← map_mul]
    show MvPowerSeries.C (c * c⁻¹) = 1
    rw [mul_inv_cancel₀ hc, map_one]
  refine ⟨u * tateConst ρ c⁻¹, ?_⟩
  have hv' : algebraMap _ (tateGaussField C' 0 ρ) v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
  rw [eq_div_iff hv', map_mul, mul_assoc, ← map_mul, mul_comm (tateConst ρ c⁻¹), hvi, map_one, mul_one]

theorem charpolyApproxAtRadius_of (hred : reductionModSmallExists) (hlc : liftedSeriesReductionPolynomial) (hiv : charpolyLatticeReductionModSmall) (hnag : tateNagataSubstitution) : charpolyApproxAtRadius := by
  intro C' _ _ _ _ _ g r hr hr1 har n m _ d κ hdb X hXD hε0 hε1 hc0 hκ b A hst k
  cases g with
  | zero =>
    obtain ⟨q, hq⟩ := zero_var (ρ := fun _ : Fin 0 => r)
      (A.charpoly.coeff k : tateGaussField C' 0 (fun _ : Fin 0 => r))
    refine ⟨q, q.2, ?_, ?_⟩
    · rw [← norm_algebraMap_tateGaussField_eq_gaussNorm, hq]; exact (A.charpoly.coeff k).2
    · change ‖algebraMap _ _ q - _‖ ≤ _
      rw [hq, sub_self, norm_zero]; exact X.ε0_nn
  | succ g =>
    obtain ⟨a, ha⟩ := har
    exact charpolyApproxAtRadius_succ hred hlc hiv hnag C' g r hr hr1 a ha n m X hε0 hε1 hc0 b A hst k

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

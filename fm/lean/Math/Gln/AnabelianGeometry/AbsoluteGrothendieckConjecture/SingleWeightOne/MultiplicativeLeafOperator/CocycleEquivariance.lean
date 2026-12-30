import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.TateAlgebraIsomorphism

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g R : ℕ}

def semilinearSeriesAction (ι : ℤ_[p] →+* ℂ_[p]) (a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (f : MvPowerSeries (Fin g) ℂ_[p]) : MvPowerSeries (Fin g) ℂ_[p] :=
  subst (fun k => MvPowerSeries.map ι (galoisSubstSeries p a σ k))
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) f)

theorem semilinearSeriesAction_eq (ι : ℤ_[p] →+* ℂ_[p]) (a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p])
    (σ : padicInertiaSubgroup p) (f : MvPowerSeries (Fin g) ℂ_[p]) :
    semilinearSeriesAction ι a σ f = subst (fun k => MvPowerSeries.map ι (galoisSubstSeries p a σ k))
      ((fun I => σ • coeff I f : MvPowerSeries (Fin g) ℂ_[p])) := rfl

theorem PzC_const (ι : ℤ_[p] →+* ℂ_[p]) (a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p])
    (σ : padicInertiaSubgroup p) (k : Fin g) : constantCoeff (MvPowerSeries.map ι (galoisSubstSeries p a σ k)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    galoisSubstSeries_const, map_zero]

theorem coeff_actC (ι : ℤ_[p] →+* ℂ_[p]) (a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p])
    (σ : padicInertiaSubgroup p) (F G : MvPowerSeries (Fin g) ℂ_[p]) (L : Fin g →₀ ℕ) :
    coeff L (F * semilinearSeriesAction ι a σ G) = ∑ M ∈ exponentBoxIic L.degree,
      (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (coeff M G) *
        coeff L (F * ∏ k, MvPowerSeries.map ι (galoisSubstSeries p a σ k) ^ M k) := by
  unfold semilinearSeriesAction
  rw [coeff_mul_subst _ _ _ (PzC_const ι a σ)]
  simp only [coeff_map]

theorem sequenceToTateSeries_equiv (ι : ℤ_[p] →+* ℂ_[p]) (a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)) (c : ℂ_[p]) (hc : c ≠ 0) (σ : padicInertiaSubgroup p)
    (v : Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    ((U σ).map (MvPowerSeries.map ι)).mulVec (fun j => semilinearSeriesAction ι a σ (sequenceToTateSeries c v j)) =
      sequenceToTateSeries c (semilinearMatrixAction p (twistedSubstMatrix ι a U c) σ v) := by
  have hsc : σ • c ≠ 0 := fun hh => hc ((smul_eq_zero_iff_eq σ).1 hh)
  funext i
  ext L
  rw [sequenceToTateSeries_coeff]
  unfold semilinearMatrixAction
  rw [tsum_eq_sum (s := (univ : Finset (Fin R)) ×ˢ exponentBoxIic L.degree)]
  swap
  · intro z hz
    have hq : L.degree < z.2.degree := by
      by_contra hle
      push Not at hle
      exact hz (Finset.mem_product.2 ⟨Finset.mem_univ _, mem_exponentBoxIic_of_degree_le hle⟩)
    rw [twistedSubstMatrix_lt ι a U c σ (x := (i, L)) (y := z) hq, zero_mul]
  rw [Finset.sum_product, Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_actC, Finset.sum_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun M _ => ?_
  have e1 : coeff L (MvPowerSeries.map ι (U σ i j) * ∏ k, MvPowerSeries.map ι (galoisSubstSeries p a σ k) ^ M k) =
      ι (twistedSubstEntryCoeff p a U σ i j L M) := by
    unfold twistedSubstEntryCoeff
    rw [← coeff_map, (MvPowerSeries.map ι).map_mul, map_prod]
    simp only [map_pow]
  rw [e1, sequenceToTateSeries_coeff, map_mul, map_inv₀, map_pow]
  unfold twistedSubstMatrix
  simp only [MulSemiringAction.toRingHom_apply]
  field_simp
  congr 1
  exact mul_comm _ _

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

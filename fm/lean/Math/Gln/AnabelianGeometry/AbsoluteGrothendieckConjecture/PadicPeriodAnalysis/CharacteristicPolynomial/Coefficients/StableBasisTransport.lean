import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.DataTransport

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)]

theorem delta_div (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (a b : polyradiusTateAlgebra C' g ρ)
    (hb : algebraMap _ (tateGaussField C' g ρ) b ≠ 0) :
    gaussFieldDerivation D hD (algebraMap _ (tateGaussField C' g ρ) a / algebraMap _ _ b) =
      (algebraMap _ _ (D a) - algebraMap _ _ a / algebraMap _ _ b * algebraMap _ _ (D b)) /
        algebraMap _ _ b := by
  have h := gaussFieldDerivation_mul D hD (algebraMap _ (tateGaussField C' g ρ) a / algebraMap _ _ b) (algebraMap _ _ b)
  rw [div_mul_cancel₀ _ hb, gaussFieldDerivation_alg, gaussFieldDerivation_alg] at h
  rw [eq_div_iff hb, h]
  ring

section iso

variable (τ : polyradiusTateAlgebra C' g ρ ≃+* polyradiusTateAlgebra C' g ρ)
  (hτ : ∀ f, polyradiusGaussNorm ρ (τ f : MvPowerSeries (Fin g) C') = polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C'))
  {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)

theorem transportOperatorData_D (f : polyradiusTateAlgebra C' g ρ) : (transportOperatorData τ hτ X).D (τ f) = τ (X.D f) := by
  show τ (X.D (τ.symm (τ f))) = τ (X.D f)
  rw [RingEquiv.symm_apply_apply]

theorem algebraMap_tateGaussField_ne_zero (b : polyradiusTateAlgebra C' g ρ) (hb : b ∈ nonZeroDivisors (polyradiusTateAlgebra C' g ρ)) :
    algebraMap _ (tateGaussField C' g ρ) b ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

theorem transportOperatorData_delta (x : tateGaussField C' g ρ) :
    (transportOperatorData τ hτ X).δ (gaussFieldAut τ x) = gaussFieldAut τ (X.δ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g ρ) x
  have hb' : τ b ∈ nonZeroDivisors (polyradiusTateAlgebra C' g ρ) :=
    map_mem_nonZeroDivisors τ τ.injective hb
  show gaussFieldDerivation (transportOperatorData τ hτ X).D (transportOperatorData τ hτ X).D_leib _ =
    gaussFieldAut τ (gaussFieldDerivation X.D X.D_leib _)
  rw [map_div₀, gaussFieldAut_alg, gaussFieldAut_alg, delta_div _ _ _ _ (algebraMap_tateGaussField_ne_zero _ hb'),
    delta_div _ _ _ _ (algebraMap_tateGaussField_ne_zero _ hb), transportOperatorData_D, transportOperatorData_D]
  simp only [map_div₀, map_sub, map_mul, gaussFieldAut_alg]

theorem transportOperatorData_eK : (transportOperatorData τ hτ X).eK = X.eK.map (gaussFieldAut τ) := by
  ext i j
  simp only [gaussPointOperatorData.eK, Matrix.map_apply]
  exact (gaussFieldAut_alg τ _).symm

theorem transportOperatorData_Ut_map (v : Fin n → tateGaussField C' g ρ) :
    (transportOperatorData τ hτ X).GaussFieldExtendedOperator (fun i => gaussFieldAut τ (v i)) = fun i => gaussFieldAut τ (X.GaussFieldExtendedOperator v i) := by
  have hU : ∀ j, (transportOperatorData τ hτ X).U ((transportOperatorData τ hτ X).col j) = coordinatewiseRingEquivMap τ (X.U (X.col j)) := by
    intro j
    show coordinatewiseRingEquivMap τ (X.U (coordinatewiseRingEquivMap τ.symm ((transportOperatorData τ hτ X).col j))) = _
    congr 2
    funext l
    simp [coordinatewiseRingEquivMap_apply, gaussPointOperatorData.col, transportOperatorData]
  funext i
  simp only [gaussPointOperatorData.GaussFieldExtendedOperator, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, hU, transportOperatorData_eK]
  congr 1
  · have := map_ringEquiv_mulVec_apply (gaussFieldAut τ) X.eK (fun i => X.δ (v i))
    have h2 : (fun i => (transportOperatorData τ hτ X).δ (gaussFieldAut τ (v i))) = fun i => gaussFieldAut τ (X.δ (v i)) := by
      funext i; exact transportOperatorData_delta τ hτ X (v i)
    rw [h2, this]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gaussPointOperatorData.ι, coordinatewiseRingEquivMap_apply, gaussFieldAut_alg]

def gaussValuationRingAutMap : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ) →+* AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ) :=
  ((gaussFieldAut τ : tateGaussField C' g ρ →+* tateGaussField C' g ρ).comp (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)).subtype).codRestrict
    (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)) (fun x => by
      show ‖gaussFieldAut τ x‖ ≤ 1
      rw [gaussFieldAut_norm τ hτ]
      exact x.2)

theorem gaussValuationRingAutMap_coe (x : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)) :
    ((gaussValuationRingAutMap τ hτ x : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)) : tateGaussField C' g ρ) = gaussFieldAut τ x := rfl

theorem transportOperatorData_charpoly (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))) (k : ℕ) :
    ((A.map (gaussValuationRingAutMap τ hτ)).charpoly.coeff k : tateGaussField C' g ρ) = gaussFieldAut τ (A.charpoly.coeff k) := by
  rw [Matrix.charpoly_map, Polynomial.coeff_map]
  rfl

end iso

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

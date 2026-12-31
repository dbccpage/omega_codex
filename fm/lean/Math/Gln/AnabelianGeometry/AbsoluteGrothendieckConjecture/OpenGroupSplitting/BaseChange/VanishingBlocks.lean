import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.CrossCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.Logarithm

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ps_sum_C {h m n o : ℕ} (A : Matrix (Fin m) (Fin n) ℂ_[p]) (B : Matrix (Fin n) (Fin o) ℂ_[p])
    (f : Fin o → padicComplexPowerSeries p h) (i : Fin m) :
    ∑ k, C (A i k) * ∑ j, C (B k j) * f j = ∑ j, C ((A * B) i j) * f j := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.sum_mul]

variable {d e d' e' : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {act' : OpenInertiaAction p (d' + 1 + e')}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
  {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
  {σ0 : padicAbsGaloisGroup p} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p} {M : Fin (d + 1 + e) → Fin (d' + 1 + e') → ℤ_[p]}
  {H : Subgroup (padicInertiaSubgroup p)}

theorem ps_log_Y (hHT : openActionHodgeTateData p d e act c up) (k : Fin (d + 1 + e)) :
    logOneAddX₂ p k = ∑ q, C (linearFormMatrix c up k q) * invMatrixLogCoordinate c up q := by
  simp only [invMatrixLogCoordinate]
  rw [sum_C_mul_sum_C_mul, linearFormMatrix_mul_linearFormMatrixInv hHT, sum_C_one_mul]

variable (c up c' up' σ0 M) in
def ps_B : Matrix (Fin (d + 1 + e)) (Fin (d' + 1 + e')) ℂ_[p] :=
  (linearFormMatrixInv c up).map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0) *
    (Matrix.of (fun i k => (rankOneBaseCp p).ι (M i k)) * linearFormMatrix c' up')

theorem ps_R_Y (hHT' : openActionHodgeTateData p d' e' act' c' up') (k : Fin (d + 1 + e)) :
    ps_R σ0 M (invMatrixLogCoordinate c up k) = ∑ q, C (ps_B c up c' up' σ0 M k q) * invMatrixLogCoordinate c' up' q := by
  conv_lhs => rw [invMatrixLogCoordinate]
  simp only [map_sum, map_mul, ps_R_C, ps_log]
  simp_rw [ps_log_Y hHT']
  have h1 : ∀ i, ∑ k', C ((rankOneBaseCp p).ι (M i k')) *
      ∑ q, C (linearFormMatrix c' up' k' q) * invMatrixLogCoordinate c' up' q =
      ∑ q, C ((Matrix.of (fun i k => (rankOneBaseCp p).ι (M i k)) * linearFormMatrix c' up') i q) *
        invMatrixLogCoordinate c' up' q := fun i =>
    ps_sum_C (Matrix.of (fun i k => (rankOneBaseCp p).ι (M i k))) (linearFormMatrix c' up') _ i
  simp_rw [h1]
  exact ps_sum_C ((linearFormMatrixInv c up).map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0)) _ _ k

theorem ps_B_mu (hHT' : openActionHodgeTateData p d' e' act' c' up') (k : Fin (d + 1 + e)) (q : Fin (d' + 1 + e')) :
    MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0 (ps_mu c up c' up' σ0 M q k) =
      ps_B c up c' up' σ0 M k q := by
  have hF : ∀ i, MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0
      (ps_form (appendedLinearForms c' up' q) σ0 M (Pi.single i 1)) =
      (Matrix.of (fun i k => (rankOneBaseCp p).ι (M i k)) * linearFormMatrix c' up') i q := by
    intro i
    show σ0 • (σ0⁻¹ • appendedLinearForms c' up' q (vM p M (Pi.single i 1))) = _
    refine (smul_inv_smul σ0 _).trans ?_
    rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single _ (continuous_appendedLinearForms hHT' q), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k' _ => ?_
    simp [vM, Pi.single_apply, linearFormMatrix, ps_ι_eq]
  rw [ps_mu, ps_B, Matrix.mulVec, dotProduct, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hF]
  rfl

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport

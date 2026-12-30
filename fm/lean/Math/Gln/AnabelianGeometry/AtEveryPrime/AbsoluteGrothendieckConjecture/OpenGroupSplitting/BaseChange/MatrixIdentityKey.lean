import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.MatrixIdentityKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.CrossCoefficients

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e d' e' : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {act' : OpenInertiaAction p (d' + 1 + e')}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
  {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
  {σ0 : padicAbsGaloisGroup p} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p} {M : Fin (d + 1 + e) → Fin (d' + 1 + e') → ℤ_[p]}
  {H : Subgroup (padicInertiaSubgroup p)}

theorem logHodgeTate_baseChange_key_identity_atEveryPrime (hp : 2 ≤ p) (hHT : openActionHodgeTateData p d e act c up) (hHT' : openActionHodgeTateData p d' e' act' c' up')
    (hC : IsConjugationBy p σ0 κ) (hI : IntertwinesAlong₂ p act act' κ M H)
    {th0 : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    {th' : Fin (d' + 1) → padicComplexPowerSeries p (d' + 1 + e')} {u' : Fin e' → padicComplexPowerSeries p (d' + 1 + e')}
    (hL : isLogHodgeTateDecomposition p d e c up th0 u) (hL' : isLogHodgeTateDecomposition p d' e' c' up' th' u') (i : Fin (d + 1 + e)) :
    ps_R σ0 M (∑ j, C (c j (Pi.single i 1)) * th0 j) =
      ∑ k, C ((rankOneBaseCp p).ι (M i k)) * ∑ j, C (c' j (Pi.single k 1)) * th' j := by
  set f := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0 with hf
  have hB1 : ∀ j l, ps_B c up c' up' σ0 M (Fin.castAdd e j) (Fin.natAdd (d' + 1) l) = 0 :=
    fun j l => by rw [← ps_B_mu hHT', pullback_cross_coeff_natAdd_castAdd_eq_zero_atEveryPrime hp hHT hHT' hC hI, map_zero]
  have hB2 : ∀ l j, ps_B c up c' up' σ0 M (Fin.natAdd (d + 1) l) (Fin.castAdd e' j) = 0 :=
    fun l j => by rw [← ps_B_mu hHT', pullback_cross_coeff_castAdd_natAdd_eq_zero_atEveryPrime hp hHT hHT' hC hI, map_zero]
  have hG : Matrix.of (fun i k => (rankOneBaseCp p).ι (M i k)) * linearFormMatrix c' up' =
      (linearFormMatrix c up).map f * ps_B c up c' up' σ0 M := by
    rw [ps_B, ← Matrix.mul_assoc, ← Matrix.map_mul, linearFormMatrix_mul_linearFormMatrixInv hHT,
      Matrix.map_one f (map_zero f) (map_one f), Matrix.one_mul]
  have hin : ∀ j, ∑ q, C (ps_B c up c' up' σ0 M (Fin.castAdd e j) q) * invMatrixLogCoordinate c' up' q =
      ∑ j', C (ps_B c up c' up' σ0 M (Fin.castAdd e j) (Fin.castAdd e' j')) *
        invMatrixLogCoordinate c' up' (Fin.castAdd e' j') := by
    intro j
    rw [Fin.sum_univ_add (a := d' + 1) (b := e')]
    simp [hB1]
  simp only [map_sum, map_mul, ps_R_C, th_eq_logCoordinate_castAdd₂ hHT hL, ps_R_Y hHT']
  simp only [hin, th_eq_logCoordinate_castAdd₂ hHT' hL']
  have e1 := ps_sum_C (Matrix.of fun i j => σ0 • c j (Pi.single i 1))
    (Matrix.of fun j j' => ps_B c up c' up' σ0 M (Fin.castAdd e j) (Fin.castAdd e' j'))
    (fun j' => invMatrixLogCoordinate c' up' (Fin.castAdd e' j')) i
  have e2 := ps_sum_C (Matrix.of fun i k => (rankOneBaseCp p).ι (M i k))
    (Matrix.of fun k j' => c' j' (Pi.single k 1))
    (fun j' => invMatrixLogCoordinate c' up' (Fin.castAdd e' j')) i
  simp only [Matrix.of_apply] at e1 e2
  refine (e1.trans ?_).trans e2.symm
  refine Finset.sum_congr rfl fun j' _ => ?_
  congr 2
  have h3 := congrFun (congrFun hG i) (Fin.castAdd e' j')
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add (a := d + 1) (b := e)] at h3
  simp only [Matrix.of_apply, Matrix.map_apply, linearFormMatrix_left, hB2, mul_zero,
    Finset.sum_const_zero, add_zero] at h3
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [h3]
  rfl

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport

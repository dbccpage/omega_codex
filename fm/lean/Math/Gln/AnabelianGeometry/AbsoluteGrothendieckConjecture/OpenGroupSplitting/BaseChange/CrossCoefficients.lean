import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.PullbackForms

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e d' e' : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {act' : OpenInertiaAction p (d' + 1 + e')}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
  {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
  {σ0 : padicAbsGaloisGroup p} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p} {M : Fin (d + 1 + e) → Fin (d' + 1 + e') → ℤ_[p]}
  {H : Subgroup (padicInertiaSubgroup p)}

theorem ps_form_wt (hHT' : openActionHodgeTateData p d' e' act' c' up') (hC : IsConjugationBy p σ0 κ)
    (hI : IntertwinesAlong₂ p act act' κ M H) (q : Fin (d' + 1 + e')) (τ : padicInertiaSubgroup p) (hτ : τ ∈ H)
    (a : padicRationalSpace p (d + 1 + e)) :
    ps_form (appendedLinearForms c' up' q) σ0 M (act τ a) =
      cyclotomicEigenvalue d' e' τ q * τ • ps_form (appendedLinearForms c' up' q) σ0 M a := by
  obtain ⟨-, hκG, hv⟩ := hI.2 τ hτ
  show σ0⁻¹ • appendedLinearForms c' up' q (vM p M (act τ a)) =
    _ * τ • (σ0⁻¹ • appendedLinearForms c' up' q (vM p M a))
  rw [← hv, appendedLinearForms_action hHT' (κ τ) hκG, inv_smul_cyclotomicEigenvalue_conjugation_mul hC, inv_smul_conjugation_smul hC]

variable (c up c' up' σ0 M) in
def ps_mu (q : Fin (d' + 1 + e')) : Fin (d + 1 + e) → ℂ_[p] :=
  (linearFormMatrixInv c up).mulVec fun i => ps_form (appendedLinearForms c' up' q) σ0 M (Pi.single i 1)

theorem pullback_cross_coeff_natAdd_castAdd_eq_zero (hp : 3 ≤ p) (hHT : openActionHodgeTateData p d e act c up) (hHT' : openActionHodgeTateData p d' e' act' c' up')
    (hC : IsConjugationBy p σ0 κ) (hI : IntertwinesAlong₂ p act act' κ M H) (j : Fin (d + 1)) (l : Fin e') :
    ps_mu c up c' up' σ0 M (Fin.natAdd (d' + 1) l) (Fin.castAdd e j) = 0 := by
  unfold ps_mu
  refine AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds (by omega) H (-1) _ hI.1 (by norm_num) fun τ hτ => ?_
  have h := ps_wt hHT (ps_form (appendedLinearForms c' up' (Fin.natAdd (d' + 1) l)) σ0 M)
    (ps_form_cont (continuous_appendedLinearForms hHT' _) σ0 M) τ (hI.2 τ hτ).1 _
    (ps_form_wt hHT' hC hI _ τ hτ) (Fin.castAdd e j)
  simp only [cyclotomicEigenvalue, Fin.append_left, Fin.append_right, one_mul] at h
  rw [← h, cyclotomicCharPow, zpow_neg_one, mul_left_comm, ← map_mul]
  simp [inertiaCyclotomicCharVal]

theorem pullback_cross_coeff_castAdd_natAdd_eq_zero (hp : 3 ≤ p) (hHT : openActionHodgeTateData p d e act c up) (hHT' : openActionHodgeTateData p d' e' act' c' up')
    (hC : IsConjugationBy p σ0 κ) (hI : IntertwinesAlong₂ p act act' κ M H) (j : Fin (d' + 1)) (l : Fin e) :
    ps_mu c up c' up' σ0 M (Fin.castAdd e' j) (Fin.natAdd (d + 1) l) = 0 := by
  unfold ps_mu
  refine AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds (by omega) H 1 _ hI.1 (by norm_num) fun τ hτ => ?_
  have h := ps_wt hHT (ps_form (appendedLinearForms c' up' (Fin.castAdd e' j)) σ0 M)
    (ps_form_cont (continuous_appendedLinearForms hHT' _) σ0 M) τ (hI.2 τ hτ).1 _
    (ps_form_wt hHT' hC hI _ τ hτ) (Fin.natAdd (d + 1) l)
  simp only [cyclotomicEigenvalue, Fin.append_left, Fin.append_right, mul_one] at h
  rw [cyclotomicCharPow, zpow_one]
  exact h.symm

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport

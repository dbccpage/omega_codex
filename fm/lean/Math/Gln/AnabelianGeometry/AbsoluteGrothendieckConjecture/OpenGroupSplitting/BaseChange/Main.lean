import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.MatrixIdentityKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.InertiaConjugation

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ps_pderiv_map {h : ℕ} (g : ℂ_[p] →+* ℂ_[p]) (m : Fin h) (f : padicComplexPowerSeries p h) :
    pderiv (R := ℂ_[p]) m (MvPowerSeries.map g f) = MvPowerSeries.map g (pderiv (R := ℂ_[p]) m f) := by
  ext J
  rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul]
  congr 1
  simp

theorem ps_chain {h h' : ℕ} (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (f : padicComplexPowerSeries p h)
    (k : Fin h') : pderiv (R := ℂ_[p]) k (ps_R σ0 M f) =
      ∑ i, ps_R σ0 M (pderiv (R := ℂ_[p]) i f) * pderiv (R := ℂ_[p]) k (ps_phi M i) := by
  rw [ps_R, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
    AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain (ps_hs M) (ps_phi_const M)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ps_pderiv_map, RingHom.comp_apply, RingHom.coe_coe, coe_substAlgHom]

theorem ps_E : DerivationBaseChangeCompat p := by
  intro hp d e d' e' act act' c up c' up' hHT hHT' σ0 κ M H hC hI th0 u th' u' hL hL' f
  rw [ps_R_eq, ps_R_eq]
  have hT : ∀ i, ps_R σ0 M ((1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th0 j) *
      pderiv (R := ℂ_[p]) i f) = ∑ k, (1 + X k) * (∑ j, C (c' j (Pi.single k 1)) * th' j) *
        (ps_R σ0 M (pderiv (R := ℂ_[p]) i f) * pderiv (R := ℂ_[p]) k (ps_phi M i)) := by
    intro i
    rw [map_mul, map_mul, ps_key hp hHT hHT' hC hI hL hL', map_add, map_one, ps_R_X]
    have e1 : ∀ k, (1 + X k) * (∑ j, C (c' j (Pi.single k 1)) * th' j) *
        (ps_R σ0 M (pderiv (R := ℂ_[p]) i f) * pderiv (R := ℂ_[p]) k (ps_phi M i)) =
        (∑ j, C (c' j (Pi.single k 1)) * th' j) * ps_R σ0 M (pderiv (R := ℂ_[p]) i f) *
          ((1 + X k) * pderiv (R := ℂ_[p]) k (ps_phi M i)) := fun k => by ring
    simp_rw [e1, ps_th_phi]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [senDerivation₂]
  rw [map_sum, Finset.sum_congr rfl fun i _ => hT i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ps_chain]
  exact (Finset.mul_sum _ _ _).symm

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport

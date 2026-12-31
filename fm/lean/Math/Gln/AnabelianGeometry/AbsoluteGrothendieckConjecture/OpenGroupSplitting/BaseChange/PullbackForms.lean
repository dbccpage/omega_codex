import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.WeightForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.RingMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' : ℕ}

def ps_vMh (M : Fin h → Fin h' → ℤ_[p]) : padicRationalSpace p h →+ padicRationalSpace p h' where
  toFun := vM p M
  map_zero' := by funext k; simp [vM]
  map_add' a b := by funext k; simp [vM, add_mul, Finset.sum_add_distrib]

theorem ps_vMh_cont (M : Fin h → Fin h' → ℤ_[p]) : Continuous (ps_vMh (p := p) M) := by
  refine continuous_pi fun k => ?_
  show Continuous fun a : padicRationalSpace p h => ∑ i, a i * ((M i k : ℤ_[p]) : ℚ_[p])
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

def ps_form (F : padicRationalSpace p h' →+ ℂ_[p]) (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) :
    padicRationalSpace p h →+ ℂ_[p] :=
  (DistribMulAction.toAddMonoidHom ℂ_[p] σ0⁻¹).comp (F.comp (ps_vMh M))

theorem ps_form_cont {F : padicRationalSpace p h' →+ ℂ_[p]} (hF : Continuous F) (σ0 : padicAbsGaloisGroup p)
    (M : Fin h → Fin h' → ℤ_[p]) : Continuous (ps_form F σ0 M) := by
  show Continuous fun a => galoisExtendCompletion σ0⁻¹ (F (ps_vMh M a))
  exact (galoisExtendCompletion_continuous σ0⁻¹).comp (hF.comp (ps_vMh_cont M))

variable {σ0 : padicAbsGaloisGroup p} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p}

theorem cyclotomicCharacter_conjugation (hC : IsConjugationBy p σ0 κ) (τ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (κ τ) = inertiaCyclotomicCharVal p τ := by
  show ((padicCyclotomicChar ((κ τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) =
    ((padicCyclotomicChar (τ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])
  rw [hC τ, map_mul, map_mul, map_inv, mul_comm (padicCyclotomicChar σ0), mul_assoc, mul_inv_cancel,
    mul_one]

theorem inv_smul_conjugation_smul (hC : IsConjugationBy p σ0 κ) (τ : padicInertiaSubgroup p) (y : ℂ_[p]) :
    σ0⁻¹ • ((κ τ) • y) = τ • (σ0⁻¹ • y) := by
  show σ0⁻¹ • (((κ τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • y) = (τ : padicAbsGaloisGroup p) • (σ0⁻¹ • y)
  rw [hC τ]
  calc σ0⁻¹ • (σ0 * (τ : padicAbsGaloisGroup p) * σ0⁻¹) • y = (σ0⁻¹ * (σ0 * (τ : padicAbsGaloisGroup p) * σ0⁻¹)) • y :=
        (mul_smul _ _ _).symm
    _ = ((τ : padicAbsGaloisGroup p) * σ0⁻¹) • y := by congr 1; group
    _ = (τ : padicAbsGaloisGroup p) • (σ0⁻¹ • y) := mul_smul _ _ _

theorem inv_smul_cyclotomicEigenvalue_conjugation_mul (hC : IsConjugationBy p σ0 κ) {d' e' : ℕ} (τ : padicInertiaSubgroup p) (q : Fin (d' + 1 + e')) (z : ℂ_[p]) :
    σ0⁻¹ • (cyclotomicEigenvalue d' e' (κ τ) q * z) = cyclotomicEigenvalue d' e' τ q * σ0⁻¹ • z := by
  have hs : ∀ (g : padicAbsGaloisGroup p) (x : ℂ_[p]), g • x = MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] g x :=
    fun _ _ => rfl
  rw [hs, hs, map_mul]
  congr 1
  induction q using Fin.addCases with
  | left j =>
    simp only [cyclotomicEigenvalue, Fin.append_left, cyclotomicCharacter_conjugation hC]
    rw [← hs, ps_smul_ι]
  | right l => simp only [cyclotomicEigenvalue, Fin.append_right, map_one]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport

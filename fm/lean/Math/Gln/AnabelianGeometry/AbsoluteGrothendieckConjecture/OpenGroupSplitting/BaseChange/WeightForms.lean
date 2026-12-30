import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmAction

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem ps_expand (hHT : openActionHodgeTateData p d e act c up) (φ : padicRationalSpace p (d + 1 + e) →+ ℂ_[p])
    (hφ : Continuous φ) (a : padicRationalSpace p (d + 1 + e)) :
    φ a = ∑ k, (linearFormMatrixInv c up).mulVec (fun i => φ (Pi.single i 1)) k * appendedLinearForms c up k a := by
  have hF : ∀ k, appendedLinearForms c up k a =
      ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * linearFormMatrix c up i k := fun k =>
    AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single _ (continuous_appendedLinearForms hHT k) a
  have hMN : (linearFormMatrix c up).mulVec ((linearFormMatrixInv c up).mulVec (fun i => φ (Pi.single i 1))) =
      fun i => φ (Pi.single i 1) := by
    rw [Matrix.mulVec_mulVec, linearFormMatrix_mul_linearFormMatrixInv hHT, Matrix.one_mulVec]
  rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single φ hφ a]
  simp_rw [hF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrFun hMN i
  rw [Matrix.mulVec, dotProduct] at this
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem ps_indep (hHT : openActionHodgeTateData p d e act c up) (τ : padicInertiaSubgroup p) (x : Fin (d + 1 + e) → ℂ_[p])
    (hx : ∀ a, ∑ k, x k * τ • appendedLinearForms c up k a = 0) : x = 0 := by
  set f := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] τ with hf
  have hNM : (linearFormMatrixInv c up).map f * (linearFormMatrix c up).map f = 1 := by
    rw [← Matrix.map_mul, linearFormMatrixInv_mul_linearFormMatrix hHT, Matrix.map_one f (map_zero f) (map_one f)]
  have h0 : ((linearFormMatrix c up).map f).mulVec x = 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hx (Pi.single i 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    rfl
  calc x = ((linearFormMatrixInv c up).map f * (linearFormMatrix c up).map f).mulVec x := by
        rw [hNM, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem ps_wt (hHT : openActionHodgeTateData p d e act c up) (φ : padicRationalSpace p (d + 1 + e) →+ ℂ_[p])
    (hφ : Continuous φ) (τ : padicInertiaSubgroup p) (hτ : τ ∈ act.G) (w : ℂ_[p])
    (hw : ∀ a, φ (act τ a) = w * τ • φ a) (k : Fin (d + 1 + e)) :
    (linearFormMatrixInv c up).mulVec (fun i => φ (Pi.single i 1)) k * cyclotomicEigenvalue d e τ k =
      w * τ • (linearFormMatrixInv c up).mulVec (fun i => φ (Pi.single i 1)) k := by
  set μ := (linearFormMatrixInv c up).mulVec (fun i => φ (Pi.single i 1)) with hμ
  have h := ps_indep hHT τ (fun k => μ k * cyclotomicEigenvalue d e τ k - w * τ • μ k) fun a => by
    have h1 := hw a
    rw [ps_expand hHT φ hφ, ps_expand hHT φ hφ a, ← hμ] at h1
    simp_rw [appendedLinearForms_action hHT τ hτ] at h1
    have hs : ∀ x : ℂ_[p], τ • x = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] τ x :=
      fun _ => rfl
    simp only [hs, map_sum, map_mul, Finset.mul_sum] at h1 ⊢
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    convert h1 using 2 with k _ k _
    · ring
    · ring
  exact sub_eq_zero.mp (congrFun h k)

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport

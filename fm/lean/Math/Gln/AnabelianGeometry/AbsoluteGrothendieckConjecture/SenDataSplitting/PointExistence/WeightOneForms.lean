import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.WeightForms

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def functionalCoords {h n : ℕ} (c : Fin n → (padicRationalSpace p h →+ ℂ_[p])) : Fin n → Fin h → ℂ_[p] :=
  fun j i => c j (Pi.single i 1)

theorem apply_toV_eq_form {h : ℕ} (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f) (a : Fin h → ℤ_[p]) :
    f (toV p a) = form (fun i => f (Pi.single i 1)) a := by
  rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single f hf]
  rfl

theorem toV_single_one {h : ℕ} (i : Fin h) : toV p (Pi.single i (1 : ℤ_[p])) = Pi.single i 1 := by
  funext m
  by_cases hm : m = i
  · subst hm; simp [toV]
  · simp [toV, hm]

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem eq_zero_of_sum_smul_appendedLinearForms (hHT : openActionHodgeTateData p d e act c up) (τ : padicInertiaSubgroup p) (x : Fin (d + 1 + e) → ℂ_[p])
    (hx : ∀ i, ∑ k, x k * τ • appendedLinearForms c up k (Pi.single i 1) = 0) : x = 0 := by
  set f := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] τ with hf
  have hNM : (linearFormMatrixInv c up).map f * (linearFormMatrix c up).map f = 1 := by
    rw [← Matrix.map_mul, linearFormMatrixInv_mul_linearFormMatrix hHT, Matrix.map_one f (map_zero f) (map_one f)]
  have h0 : ((linearFormMatrix c up).map f).mulVec x = 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hx i]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    rfl
  calc x = ((linearFormMatrixInv c up).map f * (linearFormMatrix c up).map f).mulVec x := by
        rw [hNM, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem weight_form_coeff_relation (hHT : openActionHodgeTateData p d e act c up) (φ : padicRationalSpace p (d + 1 + e) →+ ℂ_[p])
    (hφ : Continuous φ) (τ : padicInertiaSubgroup p) (hτ : τ ∈ act.G) (w : ℂ_[p])
    (hw : ∀ b : Fin (d + 1 + e) → ℤ_[p], φ (act τ (toV p b)) = w * τ • φ (toV p b))
    (k : Fin (d + 1 + e)) :
    (linearFormMatrixInv c up).mulVec (fun i => φ (Pi.single i 1)) k * cyclotomicEigenvalue d e τ k =
      w * τ • (linearFormMatrixInv c up).mulVec (fun i => φ (Pi.single i 1)) k := by
  set μ := (linearFormMatrixInv c up).mulVec (fun i => φ (Pi.single i 1)) with hμ
  have h := eq_zero_of_sum_smul_appendedLinearForms hHT τ (fun k => μ k * cyclotomicEigenvalue d e τ k - w * τ • μ k) fun i => by
    have h1 := hw (Pi.single i 1)
    rw [toV_single_one] at h1
    rw [ps_expand hHT φ hφ, ps_expand hHT φ hφ (Pi.single i 1), ← hμ] at h1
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
end AbsoluteGrothendieck.W71.Ex

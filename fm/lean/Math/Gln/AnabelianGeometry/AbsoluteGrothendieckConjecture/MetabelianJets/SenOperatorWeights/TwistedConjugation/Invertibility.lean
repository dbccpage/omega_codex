import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.JacobianMatrix

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem liftTwistedConj_rightInverse (X : SurfaceGroupLiftData p) (w : X.Ph) (σ : X.H0) (y : X.Ph) :
    liftTwistedConj X w σ (liftTwistedConj X (X.ρt σ⁻¹ w⁻¹) σ⁻¹ y) = y := by
  have hρ : ∀ z, X.ρt σ (X.ρt σ⁻¹ z) = z := fun z => by
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  have hι : ∀ z, X.ρt σ z⁻¹ = (X.ρt σ z)⁻¹ := fun z => map_inv _ z
  simp only [liftTwistedConj, map_mul, hι, hρ]
  group

theorem latticePushforward_pi_single {h R : ℕ} (π : Fin h → Fin h → ℤ_[p]) (r : Fin R) :
    (fun r' : Fin R => binomialSubstRingHom π ((Pi.single (Fin.castAdd 0 r) (1 : padicIntMvPowerSeries p h) : Fin (R + 0) → _) r')) =
      Pi.single r 1 := by
  funext r'
  rcases eq_or_ne r' r with rfl | hr
  · simp [Fin.castAdd]
  · rw [Pi.single_eq_of_ne (show r' ≠ Fin.castAdd 0 r from hr), map_zero, Pi.single_eq_of_ne hr]

theorem exists_twistJacobian_right_inverse {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) (w : X.Ph) (σ : X.H0)
    (h1 : ∀ y, X.pr w * X.ρ σ y * (X.pr w)⁻¹ ∈ M.V ↔ y ∈ M.V) :
    ∃ (π : Fin M.h → Fin M.h → ℤ_[p]) (J' : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
      (∀ z ∈ M.V, M.ab (X.pr w * X.ρ σ z * (X.pr w)⁻¹) = ∑ i, M.ab z i • π i) ∧
      Function.Bijective (fun z : Fin M.h → ℤ_[p] => ∑ i, z i • π i) ∧ twistJacobian X M w σ * J' = 1 ∧
      ∀ y ∈ M.V.comap X.pr, M.D (liftTwistedConj X w σ y) = (twistJacobian X M w σ).mulVec fun r => binomialSubstRingHom π (M.D y r) := by
  obtain ⟨π, hπ, hbij⟩ := exists_bijective_matrix_twistedConj X M (X.pr w) σ h1
  have hw' : X.pr (X.ρt σ⁻¹ w⁻¹) = (X.ρ σ⁻¹ (X.pr w))⁻¹ := by
    rw [X.lift.2.2.2.2.2.2.2.1, map_inv X.pr w, map_inv (X.ρ σ⁻¹) (X.pr w)]
  have e : ∀ y, X.pr (X.ρt σ⁻¹ w⁻¹) * X.ρ σ⁻¹ y * (X.pr (X.ρt σ⁻¹ w⁻¹))⁻¹ = twistedConjInv X (X.pr w) σ y := by
    intro y
    rw [hw', twistedConjInv, map_mul (X.ρ σ⁻¹), map_mul (X.ρ σ⁻¹), map_inv (X.ρ σ⁻¹) (X.pr w), inv_inv]
  have h1' : ∀ y, X.pr (X.ρt σ⁻¹ w⁻¹) * X.ρ σ⁻¹ y * (X.pr (X.ρt σ⁻¹ w⁻¹))⁻¹ ∈ M.V ↔ y ∈ M.V := by
    intro y
    rw [e]
    have hp := twistedConj_twistedConjInv X (X.pr w) σ y
    simp only [twistedConj] at hp
    constructor
    · intro h; have := (h1 _).2 h; rwa [hp] at this
    · intro h; exact (h1 _).1 (by rw [hp]; exact h)
  obtain ⟨π', hπ', -⟩ := exists_bijective_matrix_twistedConj X M (X.pr (X.ρt σ⁻¹ w⁻¹)) σ⁻¹ h1'
  have hD := foxDerivation_liftTwistedConj_eq_mulVec M w σ π (fun y hy => (h1 y).2 hy) hπ
  have hD' := foxDerivation_liftTwistedConj_eq_mulVec M (X.ρt σ⁻¹ w⁻¹) σ⁻¹ π' (fun y hy => (h1' y).2 hy) hπ'
  refine ⟨π, (twistJacobian X M (X.ρt σ⁻¹ w⁻¹) σ⁻¹).map (binomialSubstRingHom π), hπ, hbij, ?_, hD⟩
  refine Matrix.ext fun l r => ?_
  have hbr := (M.b r).2
  have hmem : liftTwistedConj X (X.ρt σ⁻¹ w⁻¹) σ⁻¹ (M.b r) ∈ M.V.comap X.pr := by
    show X.pr _ ∈ M.V
    rw [pr_liftTwistedConj]; exact (h1' _).2 hbr
  have key := congrFun (hD _ hmem) l
  rw [liftTwistedConj_rightInverse, hD' _ hbr, M.foxDerivationMatrix.2.1 r, latticePushforward_pi_single, Matrix.mulVec_single_one] at key
  simp only [Matrix.mulVec, dotProduct] at key
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.map_apply]
  exact key.symm.trans (Pi.single_apply _ _ _)

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃

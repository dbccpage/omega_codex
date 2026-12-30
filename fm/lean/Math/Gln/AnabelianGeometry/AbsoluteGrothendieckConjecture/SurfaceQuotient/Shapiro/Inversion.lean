import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sh_neg_mat (h : ℕ) :
    (fun i : Fin h => -(Pi.single i 1 : Fin h → ℤ_[p])) = (-1 : Matrix (Fin h) (Fin h) ℤ_[p]) := by
  funext i j
  simp only [Pi.neg_apply, Matrix.neg_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem sh_inv_eq (h : ℕ) (f : padicIntMvPowerSeries p h) :
    UniformWeightSurfaceGroups.inv p h f = DeterminantFactorization.push p (-1 : Matrix (Fin h) (Fin h) ℤ_[p]) f := by
  unfold UniformWeightSurfaceGroups.inv
  rw [sh_neg_mat]

theorem sh_iota (h : ℕ) : ∃ ι : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h, (∀ f, ι f = UniformWeightSurfaceGroups.inv p h f) ∧ Continuous ι ∧
    (∀ f, ι (ι f) = f) ∧ ∀ a : Fin h → ℤ_[p], ι (th p a) = th p (-a) := by
  obtain ⟨⟨R, hR⟩, h2, h3, -⟩ := (DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (-1 : Matrix (Fin h) (Fin h) ℤ_[p])
  refine ⟨R.toRingHom, fun f => (hR f).trans (sh_inv_eq h f).symm, ?_, fun f => ?_, fun a => ?_⟩
  · refine continuous_pi fun I => ?_
    rw [← continuousOn_univ]
    have key := (DeterminantFactorization.substitutionJointContinuity_holds p (padicIntMvPowerSeries p h) Set.univ h h).1 (fun _ => (-1 : Matrix (Fin h) (Fin h) ℤ_[p]))
      (fun t => t) (fun _ _ => continuousOn_const)
      (fun J => (MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] J).continuousOn) I
    exact key.congr fun t _ => congrArg (MvPowerSeries.coeff I) (hR t)
  · show R (R f) = f
    rw [hR, hR, h3, neg_mul_neg, mul_one, (DeterminantFactorization.groupRingSubstitutionRules_holds p).1]
  · show R (DeterminantFactorization.grp p a) = DeterminantFactorization.grp p (-a)
    rw [hR, h2, Matrix.vecMul_neg, Matrix.vecMul_one]

theorem sh_th_neg {h : ℕ} (a : Fin h → ℤ_[p]) : th p a * th p (-a) = 1 := by
  have e := (DeterminantFactorization.w64_GR p h).2.1 a (-a)
  rw [add_neg_cancel, (DeterminantFactorization.w64_GR p h).1] at e
  exact e.symm

theorem sh_th_zero {h : ℕ} : th p (0 : Fin h → ℤ_[p]) = 1 := (DeterminantFactorization.w64_GR p h).1

theorem sh_cancel {h m : ℕ} (hm : m ≠ 0) {x y : padicIntMvPowerSeries p h} (e : (m : padicIntMvPowerSeries p h) * x = m * y) : x = y := by
  ext I
  have h1 := congrArg (MvPowerSeries.coeff I) e
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hm) h1

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

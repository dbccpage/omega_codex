import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.DerivationOnKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.HeisenbergRelationImageCorrection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.CompatiblePairsGroup

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable (X : SurfaceGroupLiftData p) {V : Subgroup X.F} {h R : ℕ} {ab : X.F → Fin h → ℤ_[p]} {D : X.Ph → Fin R → padicIntMvPowerSeries p h}
  (hF1 : ∀ v ∈ V.comap X.pr, ∀ y ∈ V.comap X.pr, D (v * y) = D v + th p (ab (X.pr v)) • D y)
  (hab1 : ab 1 = 0)
include hF1 hab1

omit hF1 hab1 in
theorem pr_surfaceRelator_eq_one : X.pr (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen) = 1 := (X.lift.2.2.2.2.2.1 _).mpr
  (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _)))

omit hF1 hab1 in
theorem pr_padicPower_relator_eq_one (a : ℤ_[p]) : X.pr (X.e (Multiplicative.ofAdd a)) = 1 :=
  (X.lift.2.2.2.2.2.1 _).mpr (AbsoluteGrothendieck.InertiaProjectiveLifting.Lift.padicPow_commutatorProduct_mem_relationSubgroup p X.gen X.e X.lift.2.2.2.2.2.2.2.2.1
    X.lift.2.2.2.2.2.2.2.2.2.1 _)

theorem foxDerivation_conj_padicPower_relator (Q : X.Ph) (a : ℤ_[p]) :
    D (Q * X.e (Multiplicative.ofAdd a) * Q⁻¹) =
      (MvPowerSeries.C a : padicIntMvPowerSeries p h) • D (Q * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * Q⁻¹) := by
  classical
  have hx : X.pr (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen) = 1 := pr_surfaceRelator_eq_one X
  have hq : ∀ a, X.pr (Q * X.e (Multiplicative.ofAdd a) * Q⁻¹) = 1 := fun a => by simp [pr_padicPower_relator_eq_one X a]
  set Ψ : ℤ_[p] → Fin R → padicIntMvPowerSeries p h := fun a =>
    D (Q * X.e (Multiplicative.ofAdd a) * Q⁻¹) - (MvPowerSeries.C a : padicIntMvPowerSeries p h) • D (Q * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * Q⁻¹)
    with hΨ
  have hadd : ∀ a c, Ψ (a + c) = Ψ a + Ψ c := fun a c => by
    have e : Q * X.e (Multiplicative.ofAdd (a + c)) * Q⁻¹ =
        (Q * X.e (Multiplicative.ofAdd a) * Q⁻¹) * (Q * X.e (Multiplicative.ofAdd c) * Q⁻¹) := by
      rw [ofAdd_add, map_mul]; group
    simp only [hΨ]
    rw [e, foxDerivation_mul_of_pr_eq_one X hF1 hab1 (hq a) (hq c), map_add, add_smul]
    abel
  have h1 : Ψ 1 = 0 := by
    simp only [hΨ]
    rw [X.lift.2.2.2.2.2.2.2.2.2.1, map_one, one_smul, sub_self]
  have h0 : Ψ 0 = 0 := by
    simp only [hΨ]
    rw [ofAdd_zero, map_one, mul_one, mul_inv_cancel, foxDerivation_one_eq_zero X hF1 hab1, map_zero, zero_smul, sub_zero]
  have hn : ∀ n : ℕ, Ψ n = 0 := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, hadd, ih, h1, add_zero]
  have hmul : ∀ (n : ℕ) (u : ℤ_[p]), Ψ (n * u) = n • Ψ u := fun n u => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, succ_nsmul]
  have hpm : ((p : ℕ) : padicIntMvPowerSeries p h) ∈ padicSeriesMaximalIdeal p h := by
    rw [← map_natCast (MvPowerSeries.C (σ := Fin h) (R := ℤ_[p])) p]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hz : Ψ a ∈ (⊥ : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)) := by
    refine mem_submodule_of_approx_maxIdeal_pow_via_krull ⊥ (Ψ a) fun k => ⟨0, zero_mem _, fun i => ?_⟩
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec k a)
    have ea : a = (PadicInt.appr a k : ℕ) + ((p ^ k : ℕ) : ℤ_[p]) * u := by
      rw [Nat.cast_pow, mul_comm, hu]; ring
    rw [ea, hadd, hn, zero_add, hmul, Pi.zero_apply, sub_zero, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpm k)
  rw [Submodule.mem_bot] at hz
  exact sub_eq_zero.mp hz
end

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel

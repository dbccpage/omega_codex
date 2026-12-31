import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.CyclotomicAction

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem action_on_relations_equivariant (X : SurfaceGroupLiftData p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) {h R f : ℕ} {act : OpenInertiaAction p h}
    {ab : X.F → Fin h → ℤ_[p]} {b : Fin R → V.comap X.pr} {D : X.Ph → Fin R → padicIntMvPowerSeries p h}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {q : Fin f → X.Ph} (hP : Pair p X.ρ V act ab)
    (hF : IsFoxDerivationMatrix (R := R) (m := 0) p X.ρt (V.comap X.pr) (V.comap X.pr) act (fun y => ab (X.pr y)) b
      Fin.elim0 D U) :
    ∀ (σ : X.H0) (k : Fin f), (σ : padicInertiaSubgroup p) ∈ act.G → X.ρt σ (q k) * (q k)⁻¹ ∈ V.comap X.pr →
      auxiliaryActionDatum p act U σ (D (q k * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹)) =
        (MvPowerSeries.C (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) * th p (ab (X.pr (X.ρt σ (q k) * (q k)⁻¹))) :
          padicIntMvPowerSeries p h) • D (q k * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹) := by
  intro σ k hσ hu
  have hF1 : ∀ v ∈ V.comap X.pr, ∀ y ∈ V.comap X.pr, D (v * y) = D v + th p (ab (X.pr v)) • D y := hF.1
  have hab1 : ab 1 = 0 := OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1
  have hx := pr_surfaceRelator_eq_one X
  have hw : X.pr (q k * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹) = 1 := by simp [hx]
  rw [← hF.2.2.2.2 σ hσ _ (mem_comap_pr_of_pr_eq_one X hF1 hab1 hw)]
  have hx' : X.pr (X.ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen)) = 1 := by
    rw [X.lift.2.2.2.2.2.2.2.1 σ _, hx, map_one]
  have e1 : X.ρt σ (q k * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹) = (X.ρt σ (q k) * (q k)⁻¹) *
      (q k * X.ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen) * (q k)⁻¹) * (X.ρt σ (q k) * (q k)⁻¹)⁻¹ := by
    simp only [map_mul, map_inv]; group
  rw [e1, foxDerivation_conj_of_pr_eq_one X hF1 hab1 hu (by simp [hx'])]
  have hc := (X.lift.2.2.2.2.2.2.2.2.2.2 σ).2
  obtain ⟨hc1, hc0⟩ := pr_eq_one_and_deriv_eq_zero_of_mem_commutator_closure X hV hF1 hab1 hF.2.2.2.1 (q k) _ hc
  have e2 : q k * X.ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen) * (q k)⁻¹ =
      (q k * (X.ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen) *
        (X.e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))⁻¹) * (q k)⁻¹) *
      (q k * X.e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * (q k)⁻¹) := by group
  rw [e2, foxDerivation_mul_of_pr_eq_one X hF1 hab1 hc1 (by simp [pr_padicPower_relator_eq_one X]), hc0, zero_add, foxDerivation_conj_padicPower_relator X hF1 hab1 (q k), smul_smul,
    mul_comm]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel

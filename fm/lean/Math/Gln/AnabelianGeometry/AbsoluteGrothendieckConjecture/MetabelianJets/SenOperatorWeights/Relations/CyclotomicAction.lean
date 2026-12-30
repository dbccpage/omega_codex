import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.PadicPowers

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pr_eq_one_and_deriv_eq_zero_of_mem_commutator_closure (X : SurfaceGroupLiftData p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h R : ℕ}
    {ab : X.F → Fin h → ℤ_[p]} {D : X.Ph → Fin R → padicIntMvPowerSeries p h}
    (hF1 : ∀ v ∈ V.comap X.pr, ∀ y ∈ V.comap X.pr, D (v * y) = D v + th p (ab (X.pr v)) • D y)
    (hab1 : ab 1 = 0)
    (hlc : ∀ (k : ℕ) (i : Fin R),
      IsLocallyConstant fun y : V.comap X.pr => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : X.Ph) i))
    (Q c : X.Ph)
    (hc : c ∈ (⁅AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure X.gen, AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure X.gen⁆ : Subgroup X.Ph).topologicalClosure) :
    X.pr (Q * c * Q⁻¹) = 1 ∧ D (Q * c * Q⁻¹) = 0 := by
  set Rr := AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure X.gen
  have hRn : Rr.Normal := AbsoluteGrothendieck.InertiaProjectiveLifting.Lift.a_R_normal X.gen
  have hCR : (⁅Rr, Rr⁆ : Subgroup X.Ph).topologicalClosure ≤ Rr :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left _ _)
      (Subgroup.isClosed_topologicalClosure _)
  have hc' : Q * c * Q⁻¹ ∈ (⁅Rr, Rr⁆ : Subgroup X.Ph).topologicalClosure :=
    AbsoluteGrothendieck.InertiaProjectiveLifting.Lift.a_keepC X.gen (MulAut.conj Q).toMonoidHom
      ((continuous_const.mul continuous_id).mul continuous_const)
      (fun r hr => hRn.conj_mem r hr Q) c hc
  have hpr : X.pr (Q * c * Q⁻¹) = 1 := (X.lift.2.2.2.2.2.1 _).mpr (hCR hc')
  refine ⟨hpr, ?_⟩
  let T2 : Subgroup X.Ph :=
    { carrier := {z | X.pr z = 1 ∧ D z = 0}
      mul_mem' := fun {a c} ha hc => ⟨by simp [ha.1, hc.1], by
        rw [foxDerivation_mul_of_pr_eq_one X hF1 hab1 ha.1 hc.1, ha.2, hc.2, add_zero]⟩
      one_mem' := ⟨map_one _, foxDerivation_one_eq_zero X hF1 hab1⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], by rw [foxDerivation_inv_of_pr_eq_one X hF1 hab1 ha.1, ha.2, neg_zero]⟩ }
  have hT2 : ⁅Rr, Rr⁆ ≤ T2 := by
    rw [Subgroup.commutator_le]
    intro r hr s hs
    have hr1 : X.pr r = 1 := (X.lift.2.2.2.2.2.1 r).mpr hr
    have hs1 : X.pr s = 1 := (X.lift.2.2.2.2.2.1 s).mpr hs
    show X.pr _ = 1 ∧ D _ = 0
    rw [commutatorElement_def]
    exact ⟨by simp [hr1, hs1], foxDerivation_commutator_of_pr_eq_one X hF1 hab1 hr1 hs1⟩
  have hcl : Q * c * Q⁻¹ ∈ closure ((⁅Rr, Rr⁆ : Subgroup X.Ph) : Set X.Ph) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hc'
  have := foxDerivation_mem_submodule_of_mem_closure (hV.preimage X.lift.2.2.1) hlc ⊥ _ (fun a ha _ => by
    rw [Submodule.mem_bot]; exact (hT2 ha).2) (mem_comap_pr_of_pr_eq_one X hF1 hab1 hpr) hcl
  rwa [Submodule.mem_bot] at this

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel

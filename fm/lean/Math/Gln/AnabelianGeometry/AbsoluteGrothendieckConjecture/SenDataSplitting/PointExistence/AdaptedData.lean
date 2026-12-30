import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.PointFormsSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.SenOperatorInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.FormsIndependent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.ActionContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.Main

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem adapted_data_of_senCommutes (hE : AbsoluteGrothendieck.SenSplittingMarkedGroup.SenCommutesTwistedEquivariantMap p) : Ad_Cut p := by
  intro hD X M z
  obtain ⟨hsp, hinj⟩ := point_forms_span_and_separate hD z
  refine ⟨hsp, ?_⟩
  obtain ⟨-, -, act0, c0, up0, U0, hP, hF, hHT, H0, H1, n1, c1, hGal, hSen⟩ := M.ex
  have hw : ∀ j, ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧
      isCyclotomicEigenHom p X.ρ M.V H 1 (fun v : M.V => form (z.c j) (M.ab v)) := fun j => z.c_wt j
  choose Hj hHjo _ hHjE using hw
  set G' : Subgroup (padicInertiaSubgroup p) := act0.G ⊓ ⨅ j, Hj j with hG'
  have hG'o : IsOpen (G' : Set (padicInertiaSubgroup p)) := by
    rw [hG', Subgroup.coe_inf, Subgroup.coe_iInf]
    exact act0.G_open.inter (isOpen_iInter_of_finite hHjo)
  have hG'le : G' ≤ act0.G := inf_le_left
  have hG'j : ∀ σ ∈ G', ∀ j, σ ∈ Hj j := fun σ hσ j => (Subgroup.mem_iInf.mp hσ.2) j
  set act := restrictToOpenSubgroup act0 G' hG'o hG'le with hact
  set c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]) := fun j => ht_C (z.c j) with hc
  have hP' : Pair p X.ρ M.V act M.ab := restrictToOpenSubgroup_pair hP
  have hA : isJointlyContinuousAction p X.H0 X.F X.ρ := X.hyp.1.2.2.2.2.1
  have hHT' : openActionHodgeTateData p M.d M.e act c up0 := by
    refine ⟨fun σ a ha i => ht_int hP' σ a ha i, fun a => ht_cont hP' hA a,
      fun j => ht_C_cont _, hHT.2.2.2.1, fun a ha => eq_zero_of_linearForm_eq_zero z.c hinj a ha,
      fun σ hσ j a => ?_, fun σ hσ l a => ?_, fun lc lu hl => ?_⟩
    · have hσ' : σ ∈ G' := hσ
      rw [restrictToOpenSubgroup_mem hσ']
      refine linearForm_equivariant_of_integral (z.c j) (act0 σ) σ _ (fun b => ?_) a
      obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 b
      have hσ0 : σ ∈ X.H0 := hP.1 (hG'le hσ')
      have hm : X.ρ ⟨σ, hσ0⟩ v ∈ M.V := (hP.2.1 ⟨σ, hσ0⟩ (hG'le hσ') v).2 hv
      have ht : toV p (M.ab (X.ρ ⟨σ, hσ0⟩ v)) = act0 σ (toV p (M.ab v)) :=
        funext fun i => hP.2.2.2.2 ⟨σ, hσ0⟩ (hG'le hσ') v hv i
      rw [← ht, linearForm_toV_eq_form, linearForm_toV_eq_form]
      have h2 := (hHjE j).2 ⟨σ, hσ0⟩ (hG'j σ hσ' j) ⟨v, hv⟩ hm
      rw [zpow_one] at h2
      exact h2
    · have hσ' : σ ∈ G' := hσ
      rw [restrictToOpenSubgroup_mem hσ']
      exact hHT.2.2.2.2.2.2.1 σ (hG'le hσ') l a
    · exact coeffs_eq_zero_of_sum_forms_eq_zero hHT z.c z.c_ind (fun k => hsp _ (form_mem_weight_one_of_equivariant hP (c0 k) (hHT.2.2.1 k)
        fun σ hσ a => hHT.2.2.2.2.2.1 σ hσ k a)) lc lu hl
  have hGal' : galoisOpenActionCocycleData p M.h M.R act (H0 ⊓ G') U0 := restrictToOpenSubgroup_gal hGal
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : p ≠ 2 := X.hyp.1.1
    omega
  obtain ⟨H1', T', n1', c1', hSen'⟩ :=
    O.galoisDataGivesSenOperator_powerSeries p hp3 M.d M.e act c up0 hHT' M.R (H0 ⊓ G') U0 hGal'
  have hT : T' = M.T := senOperator_matrix_eq hE hp3 hHT hHT' G' hG'o
    (fun τ hτ => ⟨hG'le hτ, hτ, restrictToOpenSubgroup_mem hτ⟩) hSen hSen'
  rw [hT] at hSen'
  refine ⟨act, c, up0, U0, hP', isFoxDerivationMatrix_restrictToOpenSubgroup hF, ⟨hHT', H0 ⊓ G', H1', n1', c1', hGal', hSen'⟩,
    fun j a => linearForm_toV_eq_form _ _, hG'o, hG'le.trans hP.1, fun σ hσ u => hP.2.1 σ (hG'le hσ) u,
    fun u hu v hv j => ?_⟩
  have hm : X.ρ u v ∈ M.V := (hP.2.1 u (hG'le hu) v).2 hv
  have h2 := (hHjE j).2 u (hG'j _ hu j) ⟨v, hv⟩ hm
  rw [zpow_one] at h2
  rw [chi_eq_rankOneBaseCp_iota]
  exact h2

end
end AbsoluteGrothendieck.W71.Ex

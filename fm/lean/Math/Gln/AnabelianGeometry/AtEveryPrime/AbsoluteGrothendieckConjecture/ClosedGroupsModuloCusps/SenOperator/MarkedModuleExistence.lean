import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.MarkedModuleExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.PowerSeriesOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.WeightOneForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0
open AbsoluteGrothendieck.L0 (form chi toV GaussField₂ eps)
open AbsoluteGrothendieck.W71.Ex (exists_independent_homs_zmod two_le_rank_of_independent_homs functionalCoords apply_toV_eq_form weight_form_coeff_relation senOperator_matrix_eq_atEveryPrime chi_eq_rankOneBaseCp_iota apply_eq_linearForm_single linearForm_equivariant_of_integral linearForm_toV_eq_form coeffs_eq_zero_of_sum_forms_eq_zero
  eq_zero_of_linearForm_eq_zero restrictToOpenSubgroup isFoxDerivationMatrix_restrictToOpenSubgroup restrictToOpenSubgroup_mem restrictToOpenSubgroup_pair linearForm_sum_smul form_mem_weight_one_of_equivariant restrictToOpenSubgroup_mat restrictToOpenSubgroup_sub omv_restrictToOpenSubgroup)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem two_le_rank_markedModule_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) : 2 ≤ M.R := by
  obtain ⟨g', m, α', β', y, hMS, -, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n X.α X.β X.x
    X.hyp.1.2.2.1 X.hyp.2.1 M.V M.ex.1 ⟨0, X.hyp.2.1.1⟩
  obtain ⟨t1, t2, z1, z2, l1, l2, e1, e2, e3⟩ := exists_independent_homs_zmod p α' β' y hMS
  exact two_le_rank_of_independent_homs p M.V M.R M.b M.ex.2.1 t1 t2 z1 z2 l1 l2 e1 e2 e3

theorem exists_action_pair_isFoxDerivationMatrix_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) :
    (∀ c : Fin M.h → ℂ_[p], M.MarkedFormHasWeight₂ 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
      Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
      IsFreeSenModuleWithJetCondition p M.d M.e M.R act c up U M.T (fun r => M.ab (M.b r)) (M.D '' (Rad X.x : Set X.F)) M.lam ∧
      (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G := by
  have hE := senCommutesTwistedEquivariantMap_holds_atEveryPrime p
  obtain ⟨hsp, hinj⟩ := weight_one_mem_span_and_forms_separate_atEveryPrime (weightOneFormsDimension_holds_atEveryPrime p) z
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
  have hGal' : GalQ p act (H0 ⊓ G') U0 True := galois_condition_restrictToOpenSubgroup hGal trivial
  have hμ : ∀ j, ∃ μ : Fin (M.d + 1) → ℂ_[p], ∀ i, c j (Pi.single i 1) = ∑ k, μ k * c0 k (Pi.single i 1) := fun j => by
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp
      (mem_span_functionalCoords_of_weight_one_atEveryPrime X.hyp.1.1 hP hHT (z.c j) (z.c_wt j))
    refine ⟨μ, fun i => ?_⟩
    have h1 := congrFun hμ i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, functionalCoords] at h1
    rw [h1]
    simp [hc, ht_C_apply, Pi.single_apply, apply_ite (algebraMap ℚ_[p] ℂ_[p])]
  choose μ hμ using hμ
  have hp3 : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨H1', T', n1', c1', hSen'⟩ :=
    exists_senOperator_powerSeries_atEveryPrime p hp3 M.d M.e act c up0 hHT' M.R (H0 ⊓ G') U0 hGal'
  have hT : T' = M.T := senOperator_matrix_eq_atEveryPrime hE hp3 hHT hHT' G' hG'o
    (fun τ hτ => ⟨hG'le hτ, hτ, restrictToOpenSubgroup_mem hτ⟩) hSen hSen'
  rw [hT] at hSen'
  refine ⟨act, c, up0, U0, hP', isFoxDerivationMatrix_restrictToOpenSubgroup hF, ⟨hHT', H0 ⊓ G', H1', n1', c1',
    galois_condition_restrictToOpenSubgroup hGal (restrictToOpenSubgroup_change_weight_one_forms μ hμ hGal.2.2.2.2), hSen'⟩,
    fun j a => linearForm_toV_eq_form _ _, hG'o, hG'le.trans hP.1, fun σ hσ u => hP.2.1 σ (hG'le hσ) u,
    fun u hu v hv j => ?_⟩
  have hm : X.ρ u v ∈ M.V := (hP.2.1 u (hG'le hu) v).2 hv
  have h2 := (hHjE j).2 u (hG'j _ hu j) ⟨v, hv⟩ hm
  rw [zpow_one] at h2
  rw [chi_eq_rankOneBaseCp_iota]
  exact h2

theorem b0_upEx_atEveryPrime : Up.L0.MarkedGroupDataExist₂AtEveryPrime p := by
  refine ⟨W71.GaussFieldEmbeddings.isCompatibleRootsOfUnity_eps p, W71.GaussFieldEmbeddings.nonempty_gaussField p, trivial, fun X => ⟨trivial, ?_,
    fun M => ⟨two_le_rank_markedModule_atEveryPrime p X M, ?_, trivial, trivial, exists_action_pair_isFoxDerivationMatrix_atEveryPrime p X M⟩⟩⟩
  · intro V d e R b act ab c up hV hb hR hR0 hP hHT
    have hBas : Bas p V V b (Fin.elim0 : Fin 0 → X.F) :=
      ⟨le_rfl, hb, fun k => k.elim0, fun y hy hy' => absurd hy hy'⟩
    obtain ⟨D, U, hF, hO⟩ := OpenGroupFoxCalculus.foxDerivationExists_holds p X.H0 X.F X.ρ X.hyp.1.2.2.1 X.hyp.1.2.2.2.2.1 V V hV R 0 b Fin.elim0 hBas
      (d + 1 + e) act ab hP hP.2.1
    have hp3 : 2 ≤ p := by
      have h2 := (Fact.out : p.Prime).two_le
      have hne : 2 ≤ p := X.hyp.1.1
      omega
    have hG : ∀ Q : Prop, Q → GalQ (R := R) p act act.G U Q := fun Q hQ =>
      ⟨⟨act.G_open, le_rfl⟩, hO.1, hO.2.1, hO.2.2, hQ⟩
    obtain ⟨H1, T0, n1, c', hSen⟩ := exists_senOperator_powerSeries_atEveryPrime p hp3 d e act c up hHT R act.G U (hG _ trivial)
    obtain ⟨lam, hJ⟩ := X.good V hV hR d e R b hb act ab hP hR0 c up D U T0 hF
      ⟨hHT, act.G, H1, n1, c', hG _ trivial, hSen⟩
    exact ⟨D, T0, lam, hV, hb, act, c, up, U, hP, hF, hHT, act.G, H1, n1, c', hG _ hJ, hSen⟩
  · obtain ⟨c, hc1, hc2, -⟩ := weightOneFormsDimension_holds_atEveryPrime p X M
    exact ⟨⟨c, hc1, hc2, (W71.GaussFieldEmbeddings.nonempty_gaussField p _).some⟩⟩

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator

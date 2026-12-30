import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.WeightOneFormsSpan
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Notation


section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cleanPairModuleExists_holds_atEveryPrime : CleanPairModuleExistsAtEveryPrime p := by
  intro X V d e R b act ab c up hV hb hR hR0 hP hHT
  have hBas : Bas p V V b (Fin.elim0 : Fin 0 → X.F) :=
    ⟨le_rfl, hb, fun k => k.elim0, fun y hy hy' => absurd hy hy'⟩
  obtain ⟨D, U, hF, hG⟩ := X.good V V hV hR R 0 b Fin.elim0 hBas (d + 1 + e) act ab hP hR0 hP.2.1
  have hp3 : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨H1, T0, n1, c', hSen⟩ := O.galoisDataGivesSenOperator_powerSeries_atEveryPrime p hp3 d e act c up hHT R act.G U hG
  exact ⟨D, T0, hV, hb, act, c, up, U, hP, hF, hHT, act.G, H1, n1, c', hG, hSen⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem freeModule_rank_statement_atEveryPrime : Rk_Cut_atEveryPrime p := by
  intro X M
  obtain ⟨g', m, α', β', y, hMS, -, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n X.α X.β X.x
    X.hyp.1.2.2.1 X.hyp.2.1 M.V M.ex.1 ⟨0, X.hyp.2.1.1⟩
  obtain ⟨t1, t2, z1, z2, l1, l2, e1, e2, e3⟩ := exists_independent_homs_zmod p α' β' y hMS
  exact two_le_rank_of_independent_homs p M.V M.R M.b M.ex.2.1 t1 t2 z1 z2 l1 l2 e1 e2 e3

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {V : Subgroup X.F} {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {ab : X.F → Fin (d + 1 + e) → ℤ_[p]}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem form_functionalCoords_mem_weight_one₂_atEveryPrime (hP : Pair p X.ρ V act ab) (hHT : openActionHodgeTateData p d e act c up) (j : Fin (d + 1)) :
    (fun v : V => form (functionalCoords c j) (ab v)) ∈ HomsOfWeight₂ p X.ρ V 1 := by
  have hfe : ∀ a, form (functionalCoords c j) a = c j (toV p a) := fun a =>
    (apply_toV_eq_form (c j) (hHT.2.2.1 j) a).symm
  have hab : ∀ i, Continuous fun v : V => ab v i := fun i =>
    (hP.2.2.1 i).1.comp_continuous continuous_subtype_val fun v => v.2
  rw [HomsOfWeight₂, Set.mem_setOf_eq]
  refine ⟨act.G, act.G_open, hP.1, ⟨?_, fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · simp_rw [hfe]
    exact (hHT.2.2.1 j).comp (continuous_pi fun i => continuous_subtype_val.comp (hab i))
  · simp only [hfe]
    rw [← map_add]
    congr 1
    funext i
    have h := (hP.2.2.1 i).2 u u.2 v v.2
    simp only at h
    simp [toV, h]
  · simp only [hfe]
    have ht : toV p (ab (X.ρ σ (u : X.F))) = act (σ : padicInertiaSubgroup p) (toV p (ab u)) :=
      funext fun i => hP.2.2.2.2 σ hσ u u.2 i
    rw [ht, hHT.2.2.2.2.2.1 _ hσ j, zpow_one]

theorem weight_one_form_mem_span_functionalCoords_atEveryPrime (hp2 : 2 ≤ p) (hP : Pair p X.ρ V act ab) (hHT : openActionHodgeTateData p d e act c up)
    (c' : Fin (d + 1 + e) → ℂ_[p]) (hc' : (fun v : V => form c' (ab v)) ∈ HomsOfWeight₂ p X.ρ V 1) :
    c' ∈ Submodule.span ℂ_[p] (Set.range (functionalCoords c)) := by
  rw [HomsOfWeight₂, Set.mem_setOf_eq] at hc'
  obtain ⟨H, hHo, hH0, -, hE⟩ := hc'
  let Φ : padicRationalSpace p (d + 1 + e) →+ ℂ_[p] :=
    AddMonoidHom.mk' (fun a => ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * c' i)
      (fun a b => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])
  have hΦc : Continuous Φ := by
    show Continuous fun a : padicRationalSpace p (d + 1 + e) => ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * c' i
    exact continuous_finsetSum _ fun i _ =>
      (AbsoluteGrothendieck.MultivariableSenOperator.Inst.continuous_algebraMap_padic_padicComplex₂.comp (continuous_apply i)).mul continuous_const
  have hΦe : ∀ i, Φ (Pi.single i 1) = c' i := fun i => by simp [Φ, Pi.single_apply]
  have hΦf : ∀ b, Φ (toV p b) = form c' b := fun b => rfl
  set μ := (linearFormMatrixInv c up).mulVec (fun i => Φ (Pi.single i 1)) with hμ
  have hG : IsOpen ((H ⊓ act.G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter act.G_open
  have hup : ∀ l, μ (Fin.natAdd (d + 1) l) = 0 := fun l =>
    AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime hp2 _ 1 _ hG one_ne_zero fun σ hσ => by
      have hσ' := Subgroup.mem_inf.mp hσ
      have hw : ∀ b, Φ (act σ (toV p b)) = cyclotomicCharPow p σ 1 * σ • Φ (toV p b) := by
        intro b
        obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 b
        have hm : X.ρ ⟨σ, hH0 hσ'.1⟩ v ∈ V := (hP.2.1 ⟨σ, hH0 hσ'.1⟩ hσ'.2 v).2 hv
        have ht : toV p (ab (X.ρ ⟨σ, hH0 hσ'.1⟩ v)) = act σ (toV p (ab v)) :=
          funext fun i => hP.2.2.2.2 ⟨σ, hH0 hσ'.1⟩ hσ'.2 v hv i
        rw [← ht, hΦf, hΦf]
        exact hE ⟨σ, hH0 hσ'.1⟩ hσ'.1 ⟨v, hv⟩ hm
      have h := weight_form_coeff_relation hHT Φ hΦc σ hσ'.2 _ hw (Fin.natAdd (d + 1) l)
      rw [← hμ, cyclotomicEigenvalue, Fin.append_right, mul_one] at h
      exact h.symm
  have hc : c' = ∑ j, μ (Fin.castAdd e j) • functionalCoords c j := by
    funext i
    rw [← hΦe i, ps_expand hHT Φ hΦc, ← hμ, Fin.sum_univ_add]
    simp only [hup, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, appendedLinearForms, Fin.append_left, functionalCoords]
  rw [hc]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem weight_one_mem_span_point_coords_atEveryPrime (hD : Dim_Cut_atEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) :
    (∀ c' : Fin M.h → ℂ_[p], M.MarkedFormHasWeight 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
    ∀ b : M.B, (∀ j, form (z.c j) b = 0) → b = 0 := by
  obtain ⟨c, _, hc2, hc3, hc4⟩ := hD X M
  have hle : Submodule.span ℂ_[p] (Set.range z.c) ≤ Submodule.span ℂ_[p] (Set.range c) :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hc3 _ (z.c_wt j))
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card z.c_ind, finrank_span_eq_card hc2])
  refine ⟨fun c' hc' => by rw [heq]; exact hc3 c' hc', fun b hb => hc4 b fun k => ?_⟩
  have hk : c k ∈ Submodule.span ℂ_[p] (Set.range z.c) := by
    rw [heq]; exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp hk
  rw [← hμ, ← linearForm_toV_eq_form, linearForm_sum_smul]
  simp only [linearForm_toV_eq_form, hb, mul_zero, Finset.sum_const_zero]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weight_one_dimension_statement_atEveryPrime : Dim_Cut_atEveryPrime p := by
  intro X M
  obtain ⟨-, -, act, c, up, U, hP, -, hB⟩ := M.ex
  have hHT := hB.1
  refine ⟨functionalCoords c, fun j => form_functionalCoords_mem_weight_one₂_atEveryPrime hP hHT j, ?_, fun c' hc' => weight_one_form_mem_span_functionalCoords_atEveryPrime X.hyp.1.1 hP hHT c' hc', ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hz : ∀ a, ∑ j, g j * c j a + ∑ l, (0 : Fin M.e → ℂ_[p]) l * up l a = 0 := by
      intro a
      have h1 := congrArg (fun w => ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * w i) hg
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum] at h1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      calc ∑ j, g j * c j a
          = ∑ j, ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * (g j * functionalCoords c j i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (c j) (hHT.2.2.1 j) a, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [functionalCoords]
            ring
        _ = 0 := by rw [Finset.sum_comm]; exact h1
    have h := (hHT.2.2.2.2.2.2.2 g 0 hz).1
    exact fun j => congrFun h j
  · intro a ha
    have h0 := hHT.2.2.2.2.1 (toV p a) fun j => by
      rw [apply_toV_eq_form (c j) (hHT.2.2.1 j)]
      exact ha j
    funext i
    have h1 := congrFun h0 i
    simp only [toV, Pi.zero_apply] at h1
    rw [Pi.zero_apply]
    exact PadicInt.coe_eq_zero.mp h1

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem adjoint_statement_of_sen_commutes_atEveryPrime (hE : AbsoluteGrothendieck.SenSplittingMarkedGroup.SenCommutesTwistedEquivariantMapAtEveryPrime p) : Ad_Cut_atEveryPrime p := by
  intro hD X M z
  obtain ⟨hsp, hinj⟩ := weight_one_mem_span_point_coords_atEveryPrime hD z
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
  have hp3 : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨H1', T', n1', c1', hSen'⟩ :=
    O.galoisDataGivesSenOperator_powerSeries_atEveryPrime p hp3 M.d M.e act c up0 hHT' M.R (H0 ⊓ G') U0 hGal'
  have hT : T' = M.T := senOperator_matrix_eq_atEveryPrime hE hp3 hHT hHT' G' hG'o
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

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem ex_main_atEveryPrime (he : isCompatibleRootsOfUnity p (eps p)) (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : MarkedGroupDataExistAtEveryPrime p :=
  ex_of_atEveryPrime p (@cleanPairModuleExists_holds_atEveryPrime p _) (@freeModule_rank_statement_atEveryPrime p _) (@weight_one_dimension_statement_atEveryPrime p _) (@adjoint_statement_of_sen_commutes_atEveryPrime p _ (senCommutesTwistedEquivariantMap_holds_atEveryPrime p)) he hG

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex

end

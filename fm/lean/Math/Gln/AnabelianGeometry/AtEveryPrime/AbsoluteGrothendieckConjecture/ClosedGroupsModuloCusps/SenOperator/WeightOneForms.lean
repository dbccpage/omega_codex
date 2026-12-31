import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.WeightOneForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.SenOperatorInvariance

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
open AbsoluteGrothendieck.L0 (form chi toV GaussField₂ eps)
open AbsoluteGrothendieck.W71.Ex (functionalCoords apply_toV_eq_form weight_form_coeff_relation senOperator_matrix_eq_atEveryPrime chi_eq_rankOneBaseCp_iota apply_eq_linearForm_single linearForm_equivariant_of_integral linearForm_toV_eq_form coeffs_eq_zero_of_sum_forms_eq_zero
  eq_zero_of_linearForm_eq_zero restrictToOpenSubgroup isFoxDerivationMatrix_restrictToOpenSubgroup restrictToOpenSubgroup_mem restrictToOpenSubgroup_pair linearForm_sum_smul form_mem_weight_one_of_equivariant restrictToOpenSubgroup_mat restrictToOpenSubgroup_sub omv_restrictToOpenSubgroup)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {V : Subgroup X.F} {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {ab : X.F → Fin (d + 1 + e) → ℤ_[p]}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem form_functionalCoords_mem_weight_one_atEveryPrime (hP : Pair p X.ρ V act ab) (hHT : openActionHodgeTateData p d e act c up) (j : Fin (d + 1)) :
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

theorem mem_span_functionalCoords_of_weight_one_atEveryPrime (hp2 : 2 ≤ p) (hP : Pair p X.ρ V act ab) (hHT : openActionHodgeTateData p d e act c up)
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

variable (p) in
def weightOneFormsDimensionAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), ∃ c : Fin (M.d + 1) → Fin M.h → ℂ_[p],
    (∀ j, M.MarkedFormHasWeight₂ 1 (c j)) ∧ LinearIndependent ℂ_[p] c ∧
    (∀ c' : Fin M.h → ℂ_[p], M.MarkedFormHasWeight₂ 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range c)) ∧
    ∀ a : M.B, (∀ j, form (c j) a = 0) → a = 0

theorem weight_one_mem_span_and_forms_separate_atEveryPrime (hD : weightOneFormsDimensionAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) :
    (∀ c' : Fin M.h → ℂ_[p], M.MarkedFormHasWeight₂ 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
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

variable (p) in
theorem weightOneFormsDimension_holds_atEveryPrime : weightOneFormsDimensionAtEveryPrime p := by
  intro X M
  obtain ⟨-, -, act, c, up, U, hP, -, hB⟩ := M.ex
  have hHT := hB.1
  refine ⟨functionalCoords c, fun j => form_functionalCoords_mem_weight_one_atEveryPrime hP hHT j, ?_, fun c' hc' => mem_span_functionalCoords_of_weight_one_atEveryPrime X.hyp.1.1 hP hHT c' hc', ?_⟩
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

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator

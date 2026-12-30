import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.ClosedGroupLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerPoints.Statement

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (CtxAtEveryPrime ModAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

theorem isQuotientMap_closedGroup_projection_atEveryPrime (X : CtxAtEveryPrime p) : IsQuotientMap X.pr := X.pr_cont.isClosedMap.isQuotientMap X.pr_cont X.pr_surjective₅

theorem isOpen_moduleSubgroup_atEveryPrime (M : ModAtEveryPrime X) : IsOpen (M.V : Set X.F) := by
  rw [← (isQuotientMap_closedGroup_projection_atEveryPrime X).isOpen_preimage]
  have : X.pr ⁻¹' (M.V : Set X.F) = M.up.V := Set.ext fun y => (M.hV y).symm
  rw [this]
  exact M.up.ex.1

theorem pair_of_pair_cover_atEveryPrime (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (h : Pair p X.P.ρ M.up.V act M.up.ab) : Pair p X.ρ M.V act M.ab := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun τ hτ => (X.mem_H0_iff₂ τ).1 (h1 hτ), fun σ hσ y => ?_, fun i => ⟨?_, fun a ha b hb => ?_⟩, fun a => ?_,
    fun σ hσ v hv i => ?_⟩
  · obtain ⟨y, rfl⟩ := X.pr_surjective₅ y
    rw [← X.pr_eq ⟨σ, h1 hσ⟩ σ rfl, ← M.hV, ← M.hV]
    exact h2 ⟨σ, h1 hσ⟩ hσ y
  · have hq := (isQuotientMap_closedGroup_projection_atEveryPrime X).restrictPreimage_isOpen (isOpen_moduleSubgroup_atEveryPrime M)
    rw [continuousOn_iff_continuous_restrict, hq.continuous_iff]
    exact ((h3 i).1.comp_continuous continuous_subtype_val fun y => (M.hV _).2 y.2).congr fun y =>
      congrFun (M.hab _ ((M.hV _).2 y.2)) i
  · obtain ⟨a, rfl⟩ := X.pr_surjective₅ a
    obtain ⟨b, rfl⟩ := X.pr_surjective₅ b
    rw [← M.hV] at ha hb
    have := (h3 i).2 a ha b hb
    simp only [M.hab _ ha, M.hab _ hb, M.hab _ (M.up.V.mul_mem ha hb), map_mul] at this
    exact this
  · obtain ⟨v, hv, e⟩ := h4 a
    exact ⟨X.pr v, (M.hV v).1 hv, (M.hab v hv).symm.trans e⟩
  · obtain ⟨v, rfl⟩ := X.pr_surjective₅ v
    rw [← M.hV] at hv
    have := h5 ⟨σ, h1 hσ⟩ hσ v hv i
    rw [M.hab _ ((h2 ⟨σ, h1 hσ⟩ hσ v).2 hv), X.pr_eq ⟨σ, h1 hσ⟩ σ rfl, M.hab v hv] at this
    exact this

theorem exists_closed_pair_foxDerivationMatrix_atEveryPrime (M : ModAtEveryPrime X) : IsOpen (M.V : Set X.F) ∧ True ∧
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)),
      Pair p X.ρ M.V act M.ab ∧ (Pair p X.P.ρ M.up.V act M.up.ab ∧
        IsFoxDerivationMatrix (R := M.FreeModuleRank) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U) ∧
      AbsoluteGrothendieck.L0.Bare p M.d M.e M.FreeModuleRank act c up U M.T := by
  obtain ⟨-, -, act, c, up, U, h1, h2, h3⟩ := M.up.ex
  exact ⟨isOpen_moduleSubgroup_atEveryPrime M, trivial, act, c, up, U, pair_of_pair_cover_atEveryPrime M act h1, ⟨h1, h2⟩, h3⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProductAtEveryPrime Pre0AtEveryPrime SurfaceWeightOneHomsAtEveryPrime GaloisTheoryStatementAtEveryPrime closedSurfaceTowers_Gal_atEveryPrime closedSurfaceTowers_Pnt_atEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstantsAtEveryPrime IsPtAtEveryPrime GensAtEveryPrime GeneratorsOpenStabiliserAtEveryPrime closedSurfaceTowers_Gens_atEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem_atEveryPrime)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (CtxAtEveryPrime ModAtEveryPrime PtAtEveryPrime ClosedGroupDataExistAtEveryPrime)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
open AbsoluteGrothendieck.TowerFormsPoints.CU (exists_algebraMap_eq_of_fixed_by_open₂ chi_ne_zero₃ mem_cyc_of_conj_mem_cyc_conj mul_comm_of_mem_cyc₄ cyc_le_of_isOpen_of_mem form_add_right₂ form_sum_smul₃ additiveOn_apply_padicPower additiveOn_apply_inv continuous_zc_cuspGroups)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem restrict_mem_weight_one_of_mem_weightOneHoms_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) :
    (fun v : V => w v) ∈ HomsOfWeight₂ p X.ρ V 1 := by
  obtain ⟨hwc, hwa, U, hU, hUa⟩ := hw
  refine ⟨(U.comap (padicInertiaSubgroup p).subtype) ⊓ X.H0, ?_, inf_le_right, ⟨?_, ?_⟩, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_comap]
    exact (hU.preimage continuous_subtype_val).inter X.hyp.1.2.1
  · exact hwc.comp_continuous continuous_subtype_val (fun v => v.2)
  · intro u v; exact hwa u u.2 v v.2
  · intro σ hσ u hu
    have hσU : ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ∈ U := hσ.1
    let g : A.G1 := ⟨((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem σ).1 σ.2⟩
    have hres : A.ρ1 g = X.ρ σ := A.res σ g rfl
    obtain ⟨-, he⟩ := hUa g hσU u u.2
    show w (X.ρ σ (u : X.F)) = _
    rw [← hres, he, zpow_one]
    rfl

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProductAtEveryPrime Pre0AtEveryPrime SurfaceWeightOneHomsAtEveryPrime GaloisTheoryStatementAtEveryPrime closedSurfaceTowers_Gal_atEveryPrime closedSurfaceTowers_Pnt_atEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstantsAtEveryPrime IsPtAtEveryPrime GensAtEveryPrime GeneratorsOpenStabiliserAtEveryPrime closedSurfaceTowers_Gens_atEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem_atEveryPrime)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (CtxAtEveryPrime ModAtEveryPrime PtAtEveryPrime ClosedGroupDataExistAtEveryPrime)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
open AbsoluteGrothendieck.TowerFormsPoints.CU (exists_algebraMap_eq_of_fixed_by_open₂ chi_ne_zero₃ mem_cyc_of_conj_mem_cyc_conj mul_comm_of_mem_cyc₄ cyc_le_of_isOpen_of_mem form_add_right₂ form_sum_smul₃ additiveOn_apply_padicPower additiveOn_apply_inv continuous_zc_cuspGroups)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isHom_abelianization_coordinate_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (i : Fin M.h) : IsHom p M.V (fun y => M.ab y i) := by
  obtain ⟨act, -, -, -, hP, -⟩ := (exists_closed_pair_foxDerivationMatrix_atEveryPrime M).2.2
  exact hP.2.2.1 i

theorem exists_mem_abelianization_eq_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (a : Fin M.h → ℤ_[p]) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨act, -, -, -, hP, -⟩ := (exists_closed_pair_foxDerivationMatrix_atEveryPrime M).2.2
  exact hP.2.2.2.1 a

theorem abelianization_mul_eq_add_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {x y : X.F} (hx : x ∈ M.V) (hy : y ∈ M.V) :
    M.ab (x * y) = M.ab x + M.ab y := funext fun i => (isHom_abelianization_coordinate_atEveryPrime M i).2 x hx y hy

theorem additive_map_factor_through_abelianization_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {w : X.F → ℂ_[p]} (hwc : ContinuousOn w M.V)
    (hwa : ∀ v ∈ M.V, ∀ v' ∈ M.V, w (v * v') = w v + w v') (h0 : ∀ v ∈ M.V, M.ab v = 0 → w v = 0) :
    ∃ c : Fin M.h → ℂ_[p], ∀ v ∈ M.V, w v = form c (M.ab v) := by
  classical
  have hV : IsOpen (M.V : Set X.F) := (exists_closed_pair_foxDerivationMatrix_atEveryPrime M).1
  have hP : ProP p X.F := X.hyp.1.2.2.1
  choose vi hvi habi using fun i : Fin M.h => exists_mem_abelianization_eq_atEveryPrime M (Pi.single i 1)
  choose E hEc hE1 _ using fun i => AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p hP (vi i)
  have hEV : ∀ i u, E i u ∈ M.V := fun i u => cyc_le_of_isOpen_of_mem hV (hvi i) (by
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p (E i) (hEc i) u; rwa [hE1] at this)
  refine ⟨fun i => w (vi i), ?_⟩
  have key : ∀ s : Finset (Fin M.h), ∀ v ∈ M.V, (∀ i ∉ s, M.ab v i = 0) →
      w v = form (fun i => w (vi i)) (M.ab v) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro v hv hz
      have : M.ab v = 0 := funext fun i => hz i (by simp)
      rw [h0 v hv this, this]; simp [form]
    · intro i s his ih v hv hz
      have hxV : E i (Multiplicative.ofAdd (M.ab v i)) ∈ M.V := hEV i _
      have habx : M.ab (E i (Multiplicative.ofAdd (M.ab v i))) = M.ab v i • Pi.single i 1 := by
        funext j
        have := AbsoluteGrothendieck.CrossedHomProP.Lift.padicHomOn_padic_power p M.V (fun y => M.ab y j) (isHom_abelianization_coordinate_atEveryPrime M j) (E i) (hEc i) (hEV i) (M.ab v i)
        rw [this, hE1, habi]
        simp
      have hwx : w (E i (Multiplicative.ofAdd (M.ab v i))) = GaussFieldAbelConverse.zc p (M.ab v i) * w (vi i) := by
        have := additiveOn_apply_padicPower hV hwc hwa (E i) (hEc i) (by rw [hE1]; exact hvi i) (M.ab v i)
        rwa [hE1] at this
      have hy : v * (E i (Multiplicative.ofAdd (M.ab v i)))⁻¹ ∈ M.V := M.V.mul_mem hv (M.V.inv_mem hxV)
      have hab2 := abelianization_mul_eq_add_atEveryPrime M hy hxV
      rw [inv_mul_cancel_right] at hab2
      have hw2 := hwa _ hy _ hxV
      rw [inv_mul_cancel_right] at hw2
      have hyz : ∀ j ∉ s, M.ab (v * (E i (Multiplicative.ofAdd (M.ab v i)))⁻¹) j = 0 := by
        intro j hj
        have e : M.ab (v * (E i (Multiplicative.ofAdd (M.ab v i)))⁻¹) j =
            M.ab v j - M.ab (E i (Multiplicative.ofAdd (M.ab v i))) j := by
          rw [congrFun hab2 j, Pi.add_apply]; ring
        rw [e, habx]
        by_cases hji : j = i
        · subst hji; simp
        · have := hz j (by simp [hji, hj])
          simp [hji, this]
      have h1 := ih _ hy hyz
      have hf : form (fun i => w (vi i)) (M.ab (E i (Multiplicative.ofAdd (M.ab v i)))) =
          GaussFieldAbelConverse.zc p (M.ab v i) * w (vi i) := by
        rw [habx, form, Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [hw2, h1, hwx]
      conv_rhs => rw [hab2, form_add_right₂, hf]
  intro v hv
  exact key Finset.univ v hv (fun i hi => absurd (Finset.mem_univ i) hi)

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProductAtEveryPrime Pre0AtEveryPrime SurfaceWeightOneHomsAtEveryPrime GaloisTheoryStatementAtEveryPrime closedSurfaceTowers_Gal_atEveryPrime closedSurfaceTowers_Pnt_atEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstantsAtEveryPrime IsPtAtEveryPrime GensAtEveryPrime GeneratorsOpenStabiliserAtEveryPrime closedSurfaceTowers_Gens_atEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem_atEveryPrime)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (CtxAtEveryPrime ModAtEveryPrime PtAtEveryPrime ClosedGroupDataExistAtEveryPrime)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
open AbsoluteGrothendieck.TowerFormsPoints.CU (exists_algebraMap_eq_of_fixed_by_open₂ chi_ne_zero₃ mem_cyc_of_conj_mem_cyc_conj mul_comm_of_mem_cyc₄ cyc_le_of_isOpen_of_mem form_add_right₂ form_sum_smul₃ additiveOn_apply_padicPower additiveOn_apply_inv continuous_zc_cuspGroups)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem form_abelianization_mem_weightOneHoms_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (hz : z.Alg A) (j : Fin (M.d + 1)) :
    (fun v => form (z.c j) (M.ab v)) ∈ SurfaceWeightOneHomsAtEveryPrime A M.V := by
  obtain ⟨U, hU, hUa⟩ := hz
  refine ⟨?_, fun v hv v' hv' => by simp only [abelianization_mul_eq_add_atEveryPrime M hv hv', form_add_right₂], U, hU,
    fun u hu v hv => ⟨(hUa u hu v hv).1, (hUa u hu v hv).2 j⟩⟩
  show ContinuousOn (fun v => ∑ i, GaussFieldAbelConverse.zc p (M.ab v i) * z.c j i) M.V
  exact continuousOn_finsetSum _ fun i _ =>
    (continuous_zc_cuspGroups.comp_continuousOn (isHom_abelianization_coordinate_atEveryPrime M i).1).mul continuousOn_const

theorem coeff_eq_zero_of_sum_form_abelianization_eq_zero_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (d : Fin (M.d + 1) → ℂ_[p])
    (hd : ∀ v ∈ M.V, ∑ j, d j * form (z.c j) (M.ab v) = 0) : d = 0 := by
  classical
  have h1 : ∑ j, d j • z.c j = 0 := by
    funext i
    obtain ⟨v, hv, hab⟩ := exists_mem_abelianization_eq_atEveryPrime M (Pi.single i 1)
    have := hd v hv
    rw [hab] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  funext j
  exact Fintype.linearIndependent_iff.1 z.c_ind d h1 j

theorem algebraicFormsSpan_of_existence_atEveryPrime (p : ℕ) [Fact p.Prime] (h : ClosedGroupDataExistAtEveryPrime p) : AbsoluteGrothendieck.ClosedSurfaceTowers.Pt.AlgebraicFormsSpanAtEveryPrime p := by
  intro X A M z hz hF
  refine ⟨form_abelianization_mem_weightOneHoms_atEveryPrime A M z hz, fun w hw => ?_⟩
  have h0 : ∀ v ∈ M.V, M.ab v = 0 → w v = 0 := by
    intro v hv hv0
    exact ((hF ⟨v, hv⟩).1 hv0) _ (restrict_mem_weight_one_of_mem_weightOneHoms_atEveryPrime A hw)
  obtain ⟨c, hc⟩ := additive_map_factor_through_abelianization_atEveryPrime M hw.1 hw.2.1 h0
  have hWt : M.FormHasWeight₂ 1 c := by
    have := restrict_mem_weight_one_of_mem_weightOneHoms_atEveryPrime A hw
    have he : (fun v : M.V => form c (M.ab v)) = fun v : M.V => w v :=
      funext fun v => (hc v v.2).symm
    show (fun v : M.V => form c (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V 1
    rw [he]; exact this
  have hspan := (((h.2.2.2 X).2.2 M).2.2.2.2 z).1 c hWt
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hspan
  have hwb : ∀ v ∈ M.V, w v = ∑ j, b j * form (z.c j) (M.ab v) := by
    intro v hv; rw [hc v hv, ← hb, form_sum_smul₃]
  obtain ⟨-, -, U1, hU1, hU1a⟩ := hw
  obtain ⟨U2, hU2, hU2a⟩ := hz
  let U : Subgroup (padicAbsGaloisGroup p) := U1 ⊓ U2 ⊓ A.G1
  have hUo : IsOpen (U : Set (padicAbsGaloisGroup p)) := by
    show IsOpen (((U1 ⊓ U2 ⊓ A.G1 : Subgroup (padicAbsGaloisGroup p))) : Set (padicAbsGaloisGroup p))
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hU1.inter hU2).inter A.G1_open
  have hfix : ∀ u ∈ U, ∀ j, u⁻¹ • b j = b j := by
    intro u hu
    let g : A.G1 := ⟨u, hu.2⟩
    have hgu : (g : padicAbsGaloisGroup p) = u := rfl
    have hd : ∀ v ∈ M.V, ∑ j, (u⁻¹ • b j - b j) * form (z.c j) (M.ab v) = 0 := by
      intro v hv
      obtain ⟨hρV, hwρ⟩ := hU1a g hu.1.1 v hv
      obtain ⟨-, hfρ⟩ := hU2a g hu.1.2 v hv
      rw [hwb _ hρV, hwb v hv] at hwρ
      simp only [hfρ, hgu, padicAbsGalois_smul_def, map_sum, map_mul] at hwρ
      have e1 : chi p u * ∑ j, (b j - galoisExtendCompletion u (b j)) * (galoisExtendCompletion u (form (z.c j) (M.ab v))) = 0 := by
        rw [Finset.mul_sum]
        rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hwρ
        rw [← hwρ]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e1' := (mul_eq_zero.1 e1).resolve_left (chi_ne_zero₃ u)
      have hinv : ∀ x : ℂ_[p], galoisExtendCompletion u⁻¹ (galoisExtendCompletion u x) = x := fun x => by
        rw [← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def]
        exact inv_smul_smul u x
      have e2 := congrArg (galoisExtendCompletion u⁻¹) e1'
      simp only [map_sum, map_mul, map_sub, hinv, map_zero] at e2
      simp only [padicAbsGalois_smul_def]
      exact e2
    intro j
    have := congrFun (coeff_eq_zero_of_sum_form_abelianization_eq_zero_atEveryPrime M z _ hd) j
    simp only [Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  choose a ha using fun j => exists_algebraMap_eq_of_fixed_by_open₂ U hUo (b j) (fun u hu => by
    have := hfix u⁻¹ (U.inv_mem hu) j
    rwa [inv_inv] at this)
  refine ⟨a, fun v hv => ?_⟩
  rw [hwb v hv]
  exact Finset.sum_congr rfl fun j _ => by rw [ha j]

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K

end

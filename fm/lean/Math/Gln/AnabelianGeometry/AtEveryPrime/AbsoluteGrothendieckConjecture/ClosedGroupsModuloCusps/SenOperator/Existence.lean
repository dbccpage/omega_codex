import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.MarkedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.FullModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.AlgebraicPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.SurfaceOpenSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0
open AbsoluteGrothendieck.L0 (form chi GaussField₂ eps)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p}

def markedCoverDataAtEveryPrime (hX : ClosedGroupStatementAtEveryPrime p) (B : BaseAtEveryPrime p) (hB : HasUniformSymmetricWeightsAtEveryPrime p B) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B)
    (h1 : c.n = 1) (h2 : ∀ i, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p c.ρ (c.x i)) : CtxAtEveryPrime p where
  toBaseAtEveryPrime := B
  uf := hB
  P := { H0 := B.H0, F := c.F, ρ := c.ρ, g := c.g, n := c.n, α := c.α, β := c.β, x := c.x, hyp := c.hyp
         good := hX B c hB h1 h2 }
  pr := c.pr
  pr_cont := c.pr_cont
  pr_surjective₅ := c.pr_surjective₅
  pr_ker := c.pr_ker
  mem_H0_iff₂ := fun _ => Iff.rfl
  pr_eq := fun τ τ' h y => by
    obtain rfl : τ = τ' := Subtype.ext h
    exact c.pr_eq τ y

theorem b0_One_atEveryPrime (hX : ClosedGroupStatementAtEveryPrime p) : OneCaseStatementAtEveryPrime p := by
  intro X V hV
  obtain ⟨B1, j, h1, h2, h3, h4, h5, h6⟩ := exists_surface_data_range_eq_openSubgroup_atEveryPrime p X.toBaseAtEveryPrime V hV
  obtain ⟨c, hc1, hc2⟩ := ClosedSurfaceGroupGalois.OneCuspCover.exists_one_cusp_marked_group_atEveryPrime p B1
  exact ⟨markedCoverDataAtEveryPrime hX B1 (h6 X.uf) c hc1 hc2, j, hc1, h1, h2, h3, h4, hc2, h5⟩

theorem two_le_module_rank_atEveryPrime (M : ModAtEveryPrime X) : 2 ≤ M.R := by
  have : Finite (X.F ⧸ M.V) := Subgroup.quotient_finite_of_isOpen _ (isOpen_and_exists_pair_of_module_atEveryPrime M).1
  have h1 : M.V.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h2 : 2 ≤ X.g := X.hyp.2.1.1
  have h3 : 0 < M.V.index * (2 * X.g - 2) := Nat.mul_pos (by omega) (by omega)
  unfold ModAtEveryPrime.R
  omega

theorem exists_linearMap_abelianisation_of_isFull_atEveryPrime (M M' : ModAtEveryPrime X) (hle : M'.V ≤ M.V) (hF : M'.IsFull) :
    ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v) := by
  obtain ⟨cc, hw, -, -, hinj⟩ := weightOneFormsDimension_holds_atEveryPrime p X.P M.up
  obtain ⟨-, act, hP⟩ := isOpen_and_exists_pair_of_module_atEveryPrime M
  obtain ⟨hV', act', hP'⟩ := isOpen_and_exists_pair_of_module_atEveryPrime M'
  obtain ⟨A, hA⟩ := ClosedSurfaceGroupGalois.Ey.exists_matrix_mulVec_ab hV' (a := M.ab) hP'.2.2.1 hP'.2.2.2.1
    (fun i => ⟨(hP.2.2.1 i).1.mono hle, fun u hu w hw => (hP.2.2.1 i).2 u (hle hu) w (hle hw)⟩) (fun v hv h0 => by
    refine hinj _ fun j => ?_
    have hwj := (lift_weight_iff_atEveryPrime M 1 _).1 (hw j)
    rw [ModAtEveryPrime.ClosedFormHasWeight, HomsOfWeight₂, Set.mem_setOf_eq] at hwj
    obtain ⟨H, hHo, hH0, ⟨hc, hadd⟩, hE⟩ := hwj
    refine (hF ⟨v, hv⟩).1 h0 (fun u : M'.V => form (cc j) (M.ab u)) ?_
    rw [HomsOfWeight₂, Set.mem_setOf_eq]
    refine ⟨H, hHo, hH0, ⟨?_, fun u w => hadd ⟨u, hle u.2⟩ ⟨w, hle w.2⟩⟩,
      fun σ hσ u hu => hE σ hσ ⟨u, hle u.2⟩ (hle hu)⟩
    have hin : Continuous fun u : M'.V => (⟨(u : X.F), hle u.2⟩ : M.V) :=
      continuous_subtype_val.subtype_mk _
    refine (hc.comp hin).congr fun u => ?_
    rfl)
  exact ⟨Matrix.mulVecLin A, hA⟩

theorem point_group_of_lift_atEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {U : Subgroup (padicInertiaSubgroup p)} (h : z.up.Grp U) : z.Grp U := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun τ hτ => (X.mem_H0_iff₂ τ).1 (h2 hτ), (stable_preimage_iff_atEveryPrime M.hV U).1 h3, fun u hu v hv j => ?_⟩
  obtain ⟨y, hy, rfl⟩ := exists_mem_preimage_subgroup_proj_eq_atEveryPrime M.hV hv
  have h5 := h4 ⟨u, (X.mem_H0_iff₂ u).2 u.2⟩ hu y hy j
  rw [M.hab _ ((h3 ⟨u, (X.mem_H0_iff₂ u).2 u.2⟩ hu y).2 hy), M.hab y hy, X.pr_eq _ u rfl] at h5
  exact h5

theorem b0_Ex_atEveryPrime (hX : ClosedGroupStatementAtEveryPrime p) : ClosedGroupDataExist₂AtEveryPrime p := by
  obtain ⟨he, hGF, -, hU⟩ := b0_upEx_atEveryPrime p
  refine ⟨he, hGF, fun B hB => ?_, fun X => ⟨exists_isFull_module_of_isOpen_atEveryPrime,
    fun V d e R b act ab c up hV hb hP hH => (exists_module_data_on_comap_atEveryPrime V d e R b act ab c up hV hb hP hH).1,
    fun M => ⟨two_le_module_rank_atEveryPrime M, ?_, fun A hF => exists_algebraic_point_of_isFull₂_atEveryPrime A hGF M hF, exists_linearMap_abelianisation_of_isFull_atEveryPrime M, fun z => ?_⟩⟩⟩
  · obtain ⟨c, hc1, hc2⟩ := ClosedSurfaceGroupGalois.OneCuspCover.exists_one_cusp_marked_group_atEveryPrime p B
    exact ⟨markedCoverDataAtEveryPrime hX B hB c hc1 hc2, rfl, hc1⟩
  · obtain ⟨z⟩ := ((hU X.P).2.2 M.up).2.1
    exact ⟨⟨z.c, fun j => (lift_weight_iff_atEveryPrime M 1 _).1 (z.c_wt j), z.c_ind, z.G⟩⟩
  · obtain ⟨h1, act, c, up, U, hP, hF, hB, hc, hg⟩ := ((hU X.P).2.2 M.up).2.2.2.2 z.up
    exact ⟨fun c hc => h1 c ((lift_weight_iff_atEveryPrime M 1 c).2 hc), act, c, up, U, pair_of_pair_preimage₂_atEveryPrime M.hV M.up.ex.1 M.hab hP, ⟨hP, hF⟩,
      hB, hc, point_group_of_lift_atEveryPrime z hg⟩

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator

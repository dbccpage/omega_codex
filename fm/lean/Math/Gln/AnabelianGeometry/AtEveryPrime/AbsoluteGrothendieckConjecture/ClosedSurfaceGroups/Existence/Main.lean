import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Existence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Existence.AlgebraicPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Existence.FullModule

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ey
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.L0 (form chi GaussField₂ eps)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p}

def groupWithMarkedCoverAtEveryPrime (hZ : CycleJetsHodgeTateAtEveryPrime p) (hN : ModuleJetsOfCycleJetsAtEveryPrime p) (hG : GoodOfJetsHodgeTateAtEveryPrime p) (B : BaseAtEveryPrime p) (hB : AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ) (c : CapAtEveryPrime p B)
    (h1 : c.n = 1) (h2 : ∀ i, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p c.ρ (c.x i)) : CtxAtEveryPrime p where
  toBaseAtEveryPrime := B
  htm := hB
  P := { H0 := B.H0, F := c.F, ρ := c.ρ, g := c.g, n := c.n, α := c.α, β := c.β, x := c.x, hyp := c.hyp
         good := hG B c (hN hZ B c h1 h2 hB) }
  pr := c.pr
  pr_cont := c.pr_cont
  pr_surjective₅ := c.pr_surjective₅
  pr_ker := c.pr_ker
  mem_H0_iff₂ := fun _ => Iff.rfl
  pr_eq := fun τ τ' h y => by
    obtain rfl : τ = τ' := Subtype.ext h
    exact c.pr_eq τ y

theorem weightOneForm_rk_atEveryPrime (M : ModAtEveryPrime X) : 2 ≤ M.R := by
  have : Finite (X.F ⧸ M.V) := Subgroup.quotient_finite_of_isOpen _ (isOpen_and_exists_pair_atEveryPrime M).1
  have h1 : M.V.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h2 : 2 ≤ X.g := X.hyp.2.1.1
  have h3 : 0 < M.V.index * (2 * X.g - 2) := Nat.mul_pos (by omega) (by omega)
  unfold ModAtEveryPrime.R
  omega

theorem exists_linearMap_ab_of_isFull_atEveryPrime (M M' : ModAtEveryPrime X) (hle : M'.V ≤ M.V) (hF : M'.IsFull) :
    ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v) := by
  obtain ⟨cc, hw, -, -, hinj⟩ := Up.W71.Ex.weight_one_dimension_statement_atEveryPrime p X.P M.up
  obtain ⟨-, act, hP⟩ := isOpen_and_exists_pair_atEveryPrime M
  obtain ⟨hV', act', hP'⟩ := isOpen_and_exists_pair_atEveryPrime M'
  obtain ⟨A, hA⟩ := exists_matrix_mulVec_ab hV' (a := M.ab) hP'.2.2.1 hP'.2.2.2.1
    (fun i => ⟨(hP.2.2.1 i).1.mono hle, fun u hu w hw => (hP.2.2.1 i).2 u (hle hu) w (hle hw)⟩) (fun v hv h0 => by
    refine hinj _ fun j => ?_
    have hwj := (up_wt_iff_atEveryPrime M 1 _).1 (hw j)
    rw [ModAtEveryPrime.FormHasWeight₂, HomsOfWeight₂, Set.mem_setOf_eq] at hwj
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

theorem point_grp_of_up_grp_atEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {U : Subgroup (padicInertiaSubgroup p)} (h : z.up.Grp U) : z.Grp U := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun τ hτ => (X.mem_H0_iff₂ τ).1 (h2 hτ), (keeps_preimage_iff_atEveryPrime M.hV U).1 h3, fun u hu v hv j => ?_⟩
  obtain ⟨y, hy, rfl⟩ := exists_lift_mem_preimage_atEveryPrime M.hV hv
  have h5 := h4 ⟨u, (X.mem_H0_iff₂ u).2 u.2⟩ hu y hy j
  rw [M.hab _ ((h3 ⟨u, (X.mem_H0_iff₂ u).2 u.2⟩ hu y).2 hy), M.hab y hy, X.pr_eq _ u rfl] at h5
  exact h5

theorem groups_modules_points_exist_atEveryPrime (hC : CapEx_Cut_atEveryPrime p) (hS : Sub_Cut_atEveryPrime p) (hZ : CycleJetsHodgeTateAtEveryPrime p) (hN : ModuleJetsOfCycleJetsAtEveryPrime p) (hG : GoodOfJetsHodgeTateAtEveryPrime p) :
    ClosedGroupDataExistAtEveryPrime p := by
  obtain ⟨he, hGF, -, hU⟩ := Up.up_Ex_atEveryPrime p
  refine ⟨he, hGF, fun B hB => ?_, fun X => ⟨exists_full_module_atEveryPrime hS,
    fun V d e R b act ab c up hV hb hP hH => (module_data_on_comap_atEveryPrime V d e R b act ab c up hV hb hP hH).1,
    fun M => ⟨weightOneForm_rk_atEveryPrime M, ?_, fun A hF => exists_algebraic_point_atEveryPrime A hGF M hF, exists_linearMap_ab_of_isFull_atEveryPrime M, fun z => ?_⟩⟩⟩
  · obtain ⟨c, hc1, hc2⟩ := hC B
    exact ⟨groupWithMarkedCoverAtEveryPrime hZ hN hG B hB c hc1 hc2, rfl, hc1⟩
  · obtain ⟨z⟩ := ((hU X.P).2.2 M.up).2.1
    exact ⟨⟨z.c, fun j => (up_wt_iff_atEveryPrime M 1 _).1 (z.c_wt j), z.c_ind, z.G⟩⟩
  · obtain ⟨h1, act, c, up, U, hP, hF, hB, hc, hg⟩ := ((hU X.P).2.2 M.up).2.2.2.2 z.up
    exact ⟨fun c hc => h1 c ((up_wt_iff_atEveryPrime M 1 c).2 hc), act, c, up, U, pair_of_pair_preimage_atEveryPrime M.hV M.up.ex.1 M.hab hP, ⟨hP, hF⟩,
      hB, hc, point_grp_of_up_grp_atEveryPrime z hg⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ey

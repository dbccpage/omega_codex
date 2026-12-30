import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Roots.OddPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.AutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.GradedPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.ClassStabilizer

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology ProPGrothendieck.VirtuallySolubleAction
theorem roots_auxiliary_of_preliminaries (au : S.CompactAutomorphismMultiplier) (fu : F.NearIdentityNodeStatement) : RCn := by
  intro p _ Y G x cG hx
  obtain ⟨-, C, _, _, _, L, J, η, U, li, lift, LJ, cJ, cη, hη, into, iJ, hU⟩ := au p Y
  have JL : ∀ e q, J (L e q) = e * J q * e⁻¹ := fun e q => li (by ext; simp [LJ])
  have cL := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding cJ iJ JL
  have c1 : ∀ e, Continuous (L e) := fun e => cL.comp (.prodMk_right e)
  obtain ⟨N, hN⟩ := fu p Y x
  obtain ⟨T, -, nT, hT⟩ := F.lc_st ({ E := C, j := J, κ := L, pr := 1, con := ⟨cJ, iJ, continuous_const⟩, inn := fun e q => ⟨JL e q, rfl⟩ } : SurfaceActionWeightCriterion.Ac Y) (hx 1 G.one_mem).1
  obtain ⟨P, hP⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : C))
    (P := fun e y => (L e y)⁻¹ * y ∈ N) fun y _ => ((cL.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one))
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  have key : P.toSubgroup ⊓ G.comap L ≤ (T.map L).comap L := fun e ⟨a, b⟩ =>
    ⟨e, (hN _ (c1 e) (fun q => interior_subset (hP a) q trivial) (hx _ b)).elim (hT e), rfl⟩
  have eG : (G.comap L).map L = G := Subgroup.map_comap_eq_self fun t m => lift t (cG t m)
  refine H.nd_of_relIndex_ne_zero (fun z => ?_) nT
  rw [← eG] at z
  replace z : ((T.map L).comap L).relIndex (G.comap L) = 0 := (Subgroup.relIndex_comap ..).trans z
  have := Subgroup.relIndex_eq_zero_of_le_left key z
  rw [Subgroup.inf_relIndex_right] at this
  exact P.toSubgroup.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero this)
end ProPGrothendieck.SO.A.U

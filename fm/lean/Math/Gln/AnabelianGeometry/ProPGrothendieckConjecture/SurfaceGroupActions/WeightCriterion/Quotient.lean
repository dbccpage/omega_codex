import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Localisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (A : Subgroup Z.E)
def actionProjectionKernel : Subgroup A := (Z.κ.comp A.subtype).ker ⊓ (Z.pr.comp A.subtype).ker
instance normal_actionProjectionKernel : (actionProjectionKernel Z A).Normal := by unfold actionProjectionKernel; infer_instance
theorem mem_actionProjectionKernel_iff (e : A) : e ∈ actionProjectionKernel Z A ↔ Z.κ e = 1 ∧ Z.pr e = 1 := Iff.rfl
theorem isClosed_actionProjectionKernel : IsClosed (actionProjectionKernel Z A : Set A) := by
  have : (actionProjectionKernel Z A : Set A) = (⋂ q, {e : A | e.1 * Z.j q * e.1⁻¹ = Z.j q}) ∩ {e : A | Z.pr e = 1} := by
    ext e
    simp only [SetLike.mem_coe, mem_actionProjectionKernel_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, ← (Z.inn _ _).1, Z.con.2.1.eq_iff, MulEquiv.ext_iff, MulAut.one_apply]
  rw [this]
  exact (isClosed_iInter fun q => isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (Z.con.2.2.comp continuous_subtype_val) continuous_const)
def quotientAction₂ (l : Z.Lo A) : Ac Y :=
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 l.1.isCompact
  haveI : IsClosed (actionProjectionKernel Z A : Set A) := isClosed_actionProjectionKernel Z A
  { E := A ⧸ actionProjectionKernel Z A
    e6 := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ (isClosed_actionProjectionKernel Z A)
    j := (QuotientGroup.mk' _).comp (Z.j.codRestrict A fun q => l.2.1 ⟨q, rfl⟩)
    κ := QuotientGroup.lift _ (Z.κ.comp A.subtype) fun _ h => h.1
    pr := QuotientGroup.lift _ (Z.pr.comp A.subtype) fun _ h => h.2
    con := by
      refine ⟨continuous_quot_mk.comp (Z.con.1.subtype_mk _), (injective_iff_map_eq_one _).2 fun q h => ?_, Continuous.quotient_lift (Z.con.2.2.comp continuous_subtype_val) _⟩
      have h1 : Z.κ (Z.j q) = 1 := ((QuotientGroup.eq_one_iff _).1 h).1
      rw [kappa_j_eq_mulAut_conj] at h1
      refine (NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_su_group Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.2 q fun s => ?_
      have h2 : q * s * q⁻¹ = s := DFunLike.congr_fun h1 s
      rw [mul_inv_eq_iff_eq_mul] at h2; exact h2.symm
    inn := by
      rintro ⟨e⟩ q
      exact ⟨congrArg (QuotientGroup.mk' (actionProjectionKernel Z A)) (Subtype.ext (Z.inn e q).1 : (⟨_, l.2.1 ⟨_, rfl⟩⟩ : A) = e * ⟨_, l.2.1 ⟨q, rfl⟩⟩ * e⁻¹), (Z.inn e q).2⟩ }
theorem exactQuotientAction_holds : ExactQuotientAction := by
  intro p _ Y Z A l
  refine ⟨quotientAction₂ Z A l, ⟨le_antisymm ?_ ?_, ?_⟩, ⟨fun e he => ⟨QuotientGroup.mk ⟨e, he⟩, trivial, rfl, rfl⟩, fun U => ?_⟩, ⟨?_, fun U => ?_⟩⟩
  · rintro ⟨e⟩ he
    have h1 : Z.pr e = 1 := he
    obtain ⟨q, hq⟩ := l.2.2.2 e e.2 h1
    refine ⟨q, QuotientGroup.eq.2 ((mem_actionProjectionKernel_iff Z A _).2 ?_)⟩
    change Z.κ ((Z.j q)⁻¹ * e) = 1 ∧ Z.pr ((Z.j q)⁻¹ * e) = 1
    simp [kappa_j_eq_mulAut_conj, hq, h1, (Z.inn 1 q).2]
  · rintro _ ⟨q, rfl⟩
    exact (Z.inn 1 q).2
  · refine Subgroup.isOpen_mono ?_ l.2.2.1
    rintro _ ⟨e, he, rfl⟩
    exact ⟨QuotientGroup.mk ⟨e, he⟩, rfl⟩
  · obtain ⟨T, hT, e⟩ := isOpen_induced_iff.1 (U.isOpen.preimage (QuotientGroup.continuous_mk (N := actionProjectionKernel Z A)))
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hT (show (1 : A) ∈ Subtype.val ⁻¹' T from e ▸ U.one_mem)
    exact ⟨H.toOpenSubgroup, fun a ha h => ⟨QuotientGroup.mk ⟨a, ha⟩, trivial, (e.le (show (⟨a, ha⟩ : A) ∈ Subtype.val ⁻¹' T from hH h) :), rfl, rfl⟩⟩
  · rintro ⟨e⟩ -
    exact ⟨e, e.2, rfl, rfl⟩
  · refine ⟨⟨(U.toSubgroup.subgroupOf A).map (QuotientGroup.mk' (actionProjectionKernel Z A)), QuotientGroup.isOpenMap_coe _ (U.isOpen.preimage continuous_subtype_val)⟩, ?_⟩
    rintro _ - ⟨e, he, rfl⟩
    exact ⟨e, e.2, he, rfl, rfl⟩
end ProPGrothendieck.SurfaceActionWeightCriterion

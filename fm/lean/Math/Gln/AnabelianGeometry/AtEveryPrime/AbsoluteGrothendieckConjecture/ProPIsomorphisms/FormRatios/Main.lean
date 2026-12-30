import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FormRatios.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FormRatios.CuspStability
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerUniqueness.Uniqueness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Centralisers.Main

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.FormRatios
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8 AbsoluteGrothendieck.CrossedProductTowers.E3

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem isOpen_inf_subgroup_atEveryPrime {V W : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hW : IsOpen (W : Set X.F)) :
    IsOpen ((V ⊓ W : Subgroup X.F) : Set X.F) := hV.inter hW

def ratioFieldUnionAtEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) : IntermediateField (Qb p) T.KK where
  carrier := {z | ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ z ∈ T.CoverFunctionField V}
  mul_mem' := fun ⟨V, hV, ha⟩ ⟨W, hW, hb⟩ => ⟨V ⊓ W, isOpen_inf_subgroup_atEveryPrime hV hW,
    mul_mem (curveFunctionField_le_of_le_atEveryPrime h.gal h.om T hV (isOpen_inf_subgroup_atEveryPrime hV hW) inf_le_left ha)
      (curveFunctionField_le_of_le_atEveryPrime h.gal h.om T hW (isOpen_inf_subgroup_atEveryPrime hV hW) inf_le_right hb)⟩
  add_mem' := fun ⟨V, hV, ha⟩ ⟨W, hW, hb⟩ => ⟨V ⊓ W, isOpen_inf_subgroup_atEveryPrime hV hW,
    add_mem (curveFunctionField_le_of_le_atEveryPrime h.gal h.om T hV (isOpen_inf_subgroup_atEveryPrime hV hW) inf_le_left ha)
      (curveFunctionField_le_of_le_atEveryPrime h.gal h.om T hW (isOpen_inf_subgroup_atEveryPrime hV hW) inf_le_right hb)⟩
  algebraMap_mem' := fun r => ⟨⊤, isOpen_univ, (T.CoverFunctionField ⊤).algebraMap_mem r⟩
  inv_mem' := fun _ ⟨V, hV, ha⟩ => ⟨V, hV, inv_mem ha⟩

theorem act_mem_ratioFieldUnion_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) (e : T.E) (he : (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1) {z : T.KK}
    (hz : z ∈ ratioFieldUnionAtEveryPrime h T) : T.act e z ∈ ratioFieldUnionAtEveryPrime h T := by
  obtain ⟨V, hV, hz⟩ := hz
  rw [KY_eq_adjoin_atEveryPrime h.gal h.om T hV] at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, hw, w', hw', rfl⟩ := hx
    obtain ⟨hV', a1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime h.conj T (e : ArithSemidirectProduct₂AtEveryPrime A) hV hw
    obtain ⟨-, a2⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime h.conj T (e : ArithSemidirectProduct₂AtEveryPrime A) hV hw'
    refine ⟨_, hV', ?_⟩
    rw [TowerUniqueness.act_form_ratio₂_atEveryPrime h.gal h.om h.conj T e hV hw hw', KY_eq_adjoin_atEveryPrime h.gal h.om T hV']
    exact IntermediateField.subset_adjoin _ _ ⟨_, a1, _, a2, rfl⟩
  | algebraMap x => rw [act_algebraMap_of_right_eq_one₂_atEveryPrime T.toPre0AtEveryPrime e he]; exact (ratioFieldUnionAtEveryPrime h T).algebraMap_mem x
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem ratioFieldUnion_tower_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) : RatioFieldUnionStableFaithfulAtEveryPrime p := by
  intro X A T hF
  refine ⟨ratioFieldUnionAtEveryPrime h.w.w T, fun z => Iff.rfl, fun d z hz => ?_, fun d hd => ?_⟩
  · rw [geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (mem_geometric_group_of_full_atEveryPrime T hF d)]
    exact act_mem_ratioFieldUnion_atEveryPrime h.w.w T _ rfl hz
  · refine Zn.eq_one_of_mem_all_cusp_groups_atEveryPrime X d fun c t => ?_
    by_contra hn
    obtain ⟨N, hN, h3⟩ := (hZ X).2.2.2
    have hcl : IsClosed (Cyc (t * X.x c * t⁻¹) : Set X.F) := Subgroup.isClosed_topologicalClosure _
    have ho : IsOpen {v : X.F | v⁻¹ * d ∉ Cyc (t * X.x c * t⁻¹)} :=
      hcl.isOpen_compl.preimage (continuous_inv.mul continuous_const)
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho (by simpa using hn)
    have hV : IsOpen ((W.toSubgroup ⊓ N : Subgroup X.F) : Set X.F) := isOpen_inf_subgroup_atEveryPrime W.isOpen' hN
    obtain ⟨v, hv, i, hi, e⟩ := exists_eq_mul_mem_cyc_of_fixes_ratios_atEveryPrime h.w.w T hF hV (W83.CuspsOfOpenSubgroups₂.t3_mono_atEveryPrime X N _ inf_le_right h3)
      (m := d) (fun a ha => hd a ⟨_, hV, ha⟩) c t
    apply hW hv.1
    rw [e, inv_mul_cancel_left]
    exact hi

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.FormRatios

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.Density
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.FiniteAbelian.Basic

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {R : ℕ}

theorem lc_open {D : Type} (m : Fin R → F → D) (hm : ∀ r, IsLocallyConstant (m r)) :
    ∃ U : OpenNormalSubgroup F, ∀ u ∈ U, ∀ r w, m r (w * u) = m r w := by
  have h : ∀ᶠ u in 𝓝 (1 : F), ∀ w ∈ (Set.univ : Set F), ∀ r, m r (w * u) = m r w := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    refine eventually_all.2 fun r => ?_
    have h1 : IsLocallyConstant fun z : F × F => m r (z.2 * z.1) :=
      (hm r).comp_continuous (continuous_snd.mul continuous_fst)
    have h2 : IsLocallyConstant fun z : F × F => m r z.2 := (hm r).comp_continuous continuous_snd
    filter_upwards [h1.eventually_eq (1, y), h2.eventually_eq (1, y)] with z hz1 hz2
    rw [hz1, hz2, mul_one]
  obtain ⟨O, hO, hOo, h1⟩ := mem_nhds_iff.1 h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hOo h1
  exact ⟨U, fun u hu r w => hO (hU hu) w trivial r⟩

theorem exists_locallyConstant_differences_aux {b : Fin R → (⊤ : Subgroup F)} (hP : ProP p F) (hF : IsFreeProPBasis p ⊤ R b) {D : Type} [Group D]
    [Finite D] (hD : IsPGroup p D) (m : Fin R → F → D) (hm : ∀ r, IsLocallyConstant (m r)) :
    ∃ h : F → D, IsLocallyConstant h ∧ ∀ r w, h (w * b r) = h w * m r w := by
  obtain ⟨U, hU⟩ := lc_open m hm
  have hfin : Finite (F ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨n, hn⟩ := hP U.toSubgroup U.isOpen inferInstance
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hD
  have hQ : IsPGroup p (F ⧸ U.toSubgroup) := IsPGroup.of_card hn
  have hW : IsPGroup p (RegularWreathProduct D (F ⧸ U.toSubgroup)) :=
    IsPGroup.of_card (n := k * p ^ n + n) (by
      rw [RegularWreathProduct.card, hk, show Nat.card (F ⧸ U.toSubgroup) = p ^ n from hn, ← pow_mul, pow_add])
  obtain ⟨f, ⟨hf, hfb⟩, -⟩ := hF _ hW fun r => ⟨fun q => m r (q⁻¹).out, ((b r : F) : F ⧸ U.toSubgroup)⟩
  have hmk : IsLocallyConstant fun w : (⊤ : Subgroup F) => ((w : F) : F ⧸ U.toSubgroup) := by
    have := QuotientGroup.discreteTopology U.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have hr : RegularWreathProduct.rightHom.comp f = (QuotientGroup.mk' U.toSubgroup).comp (Subgroup.subtype ⊤) :=
    (hF _ hQ fun r => ((b r : F) : F ⧸ U.toSubgroup)).unique
      ⟨hf.comp RegularWreathProduct.right, fun r => by simp [hfb]⟩ ⟨hmk, fun r => rfl⟩
  refine ⟨fun w => (f ⟨w, trivial⟩).left 1,
    (hf.comp_continuous (continuous_id.subtype_mk _)).comp fun x => x.left 1, fun r w => ?_⟩
  have e : (⟨w * b r, trivial⟩ : (⊤ : Subgroup F)) = ⟨w, trivial⟩ * b r := rfl
  have e2 : (f ⟨w, trivial⟩).right = (w : F ⧸ U.toSubgroup) := DFunLike.congr_fun hr (⟨w, trivial⟩ : (⊤ : Subgroup F))
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup w
  show (f ⟨w * b r, trivial⟩).left 1 = _
  rw [e, map_mul, RegularWreathProduct.mul_left, hfb, e2]
  simp only [Pi.mul_apply, mul_one, inv_inv]
  rw [hu, hU u u.2]

theorem exists_locallyConstant_prescribed_differences {b : Fin R → (⊤ : Subgroup F)} (hP : ProP p F) (hF : IsFreeProPBasis p ⊤ R b) {D : Type} [CommGroup D]
    (hD : IsPGroup p D) (m : Fin R → F → D) (hm : ∀ r, IsLocallyConstant (m r)) :
    ∃ h : F → D, IsLocallyConstant h ∧ ∀ r w, h (w * b r) = h w * m r w := by
  have hS : (⋃ r, Set.range (m r)).Finite := Set.finite_iUnion fun r => (hm r).range_finite
  set A := Subgroup.closure (⋃ r, Set.range (m r)) with hA
  have : Finite (⋃ r, Set.range (m r) : Set D) := hS
  have hAp : IsPGroup p A := hD.to_subgroup A
  have : Finite A := CommGroup.finite_of_fg_isMulTorsion A fun a => by
    obtain ⟨k, hk⟩ := hAp a
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k, hk⟩
  have hmem : ∀ r w, m r w ∈ A := fun r w => Subgroup.subset_closure (Set.mem_iUnion.2 ⟨r, w, rfl⟩)
  obtain ⟨h, hh, hb⟩ := exists_locallyConstant_differences_aux hP hF hAp (fun r w => ⟨m r w, hmem r w⟩) fun r =>
    IsLocallyConstant.desc _ Subtype.val (hm r) Subtype.val_injective
  exact ⟨fun w => h w, hh.comp Subtype.val, fun r w => congrArg Subtype.val (hb r w)⟩

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂

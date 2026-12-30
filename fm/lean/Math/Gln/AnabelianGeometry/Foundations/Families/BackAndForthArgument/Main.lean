import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthArgument.Statement
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthArgument.Relation
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.Main
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Main

noncomputable section

namespace PadicSections
namespace G
namespace BackAndForthProof₂

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField BackAndForthLevels BackAndForthLimitLabels BackAndForthSteps FrameLevelRelation CurveSequenceStatements

theorem g2_of (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hLay : LimitLayers.AllLimitLayers) : BackAndForthGame.SecondAuxiliaryStatement₂ := by
  intro F hF U hU n s t hs ht hst D D' cl cl' hcl hcl'
  classical
  have hX := gamePosition_infinite F U s hs D hF
  have hX' := gamePosition_infinite F U t ht D' hF
  obtain ⟨z, z', hz, hz', hR, hc, hc'⟩ := BackAndForthProof.backAndForth_holds (NewLimitPlace F U s hs D) (NewLimitPlace F U t ht D')
    (fun S => Subtype.val ⁻¹' cl (S.image Subtype.val))
    (fun S => Subtype.val ⁻¹' cl' (S.image Subtype.val))
    (fun S => (hcl _).preimage Subtype.val_injective)
    (fun S => (hcl' _).preimage Subtype.val_injective)
    (BackAndForthRelation F U s t hs ht D D') (backAndForthRelation_nil F U s t hs ht D D' hOp hF hU hst)
    (fun zl zl' h _ _ x hx => backAndForthRelation_forth F U s t hs ht D D' hOp hF hU zl zl' h x hx)
    (fun zl zl' h _ _ x hx => backAndForthRelation_back F U s t hs ht D D' hOp hF hU zl zl' h x hx)
  refine ⟨fun N => (z N).1, fun N => (z' N).1, fun a b h => hz (Subtype.ext h),
    fun a b h => hz' (Subtype.ext h), fun N => (z N).2, fun N => (z' N).2, ?_, ?_, ?_⟩
  · intro N y hy
    by_cases hyl : y ∈ labelledPlaces (fun c => D.pl (GeneralLabelSequence F _ c)) (fun a => D.pl (PS F s hs a))
    · exact Or.inl hyl
    · right
      obtain ⟨k, hk⟩ := hc N (show (⟨y, hyl⟩ : NewLimitPlace F U s hs D) ∈ _ from by
        show y ∈ cl _
        convert hy using 2
        ext w
        simp [Finset.mem_image])
      exact ⟨k, congrArg Subtype.val hk⟩
  · intro N y hy
    by_cases hyl : y ∈ labelledPlaces (fun c => D'.pl (GeneralLabelSequence F _ c)) (fun a => D'.pl (PS F t ht a))
    · exact Or.inl hyl
    · right
      obtain ⟨k, hk⟩ := hc' N (show (⟨y, hyl⟩ : NewLimitPlace F U t ht D') ∈ _ from by
        show y ∈ cl' _
        convert hy using 2
        ext w
        simp [Finset.mem_image])
      exact ⟨k, congrArg Subtype.val hk⟩
  · intro N j
    obtain ⟨hl, o, o', hoi, hoi', ho, ho', hRo, hRo', hr⟩ := hR N
    have hN : n + (BackAndForthStatement.pre z N).length = n + N := by rw [BackAndForthStatement.pre, List.length_ofFn]
    have hN' : n + (BackAndForthStatement.pre z' N).length = n + N := by rw [BackAndForthStatement.pre, List.length_ofFn]
    have hL := hLay F hF U hU (fun i => (s i).i) D D.lay D.J D.nuL D.lim _ (tp F s o hoi ho)
      (fun i => ⟨(objectPoints_spec F (o i) (hoi i) (ho i)).1, (objectPoints_spec F (o i) (hoi i) (ho i)).2.1⟩) j
    have hL' := hLay F hF U hU (fun i => (t i).i) D' D'.lay D'.J D'.nuL D'.lim _ (tp F t o' hoi' ho')
      (fun i => ⟨(objectPoints_spec F (o' i) (hoi' i) (ho' i)).1, (objectPoints_spec F (o' i) (hoi' i) (ho' i)).2.1⟩) j
    obtain ⟨i, h1, h2, h3⟩ := (hL.and (hL'.and (hr j))).exists
    have hsame := e0_le F hOp hF (Nat.le_add_left j F.m) _ _
      (LevelMonotonicity₂.lev_le _ _ (Nat.zero_le j) _ _ h3)
    have hfun : (fun a : Fin (n + N) => D.pl (tp F s o hoi ho (Fin.cast hN.symm a))) =
        AppendedPlaces (fun a => D.pl (PS F s hs a)) (fun N => (z N).1) N := by
      funext ⟨a, ha⟩
      apply Option.some.inj
      rw [PZ_apply_eq_dite]
      refine (hRo a (by omega)).trans ?_
      unfold ptL
      split_ifs with h4
      · rfl
      · rw [BackAndForthStatement.pre, List.getElem?_ofFn, dif_pos (by omega)]
        rfl
    have hfun' : (fun a : Fin (n + N) => D'.pl (tp F t o' hoi' ho' (Fin.cast hN'.symm a))) =
        AppendedPlaces (fun a => D'.pl (PS F t ht a)) (fun N => (z' N).1) N := by
      funext ⟨a, ha⟩
      apply Option.some.inj
      rw [PZ_apply_eq_dite]
      refine (hRo' a (by omega)).trans ?_
      unfold ptL
      split_ifs with h4
      · rfl
      · rw [BackAndForthStatement.pre, List.getElem?_ofFn, dif_pos (by omega)]
        rfl
    have A : Same
        (dat (UP U (kS F)) D.Sf D.As F.l F.m F.b j (fun c => D.pl (GeneralLabelSequence F _ c)) D.nuL
          (mk U fun i => F.ze (s i).i) (fun a => D.pl (tp F s o hoi ho a)))
        (dat (UP U (kS F)) D.Sf D.As F.l F.m F.b j (fun c => D.pl (GeneralLabelSequence F _ c)) D.nuL
          (mk U fun i => F.ze (s i).i) (AppendedPlaces (fun a => D.pl (PS F s hs a)) (fun N => (z N).1) N)) := by
      rw [← hfun]
      exact LimitLayers.same_cast _ _ _ F.l F.m F.b j _ _ _ hN _
    have A' : Same
        (dat (UP U (kS F)) D'.Sf D'.As F.l F.m F.b j (fun c => D'.pl (GeneralLabelSequence F _ c)) D'.nuL
          (mk U fun i => F.ze (t i).i) (fun a => D'.pl (tp F t o' hoi' ho' a)))
        (dat (UP U (kS F)) D'.Sf D'.As F.l F.m F.b j (fun c => D'.pl (GeneralLabelSequence F _ c)) D'.nuL
          (mk U fun i => F.ze (t i).i) (AppendedPlaces (fun a => D'.pl (PS F t ht a)) (fun N => (z' N).1) N)) := by
      rw [← hfun']
      exact LimitLayers.same_cast _ _ _ F.l F.m F.b j _ _ _ hN' _
    open LimitLayers in
    exact same_trans (same_symm A) (same_trans (same_symm h1)
      (same_trans (same_symm ((objectPoints_spec F (o i) (hoi i) (ho i)).2.2 j)) (same_trans hsame
        (same_trans ((objectPoints_spec F (o' i) (hoi' i) (ho' i)).2.2 j) (same_trans h2 A')))))
end BackAndForthProof₂
end G
end PadicSections

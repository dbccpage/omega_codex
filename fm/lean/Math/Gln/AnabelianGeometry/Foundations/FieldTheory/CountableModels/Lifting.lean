import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.LiftingStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.LayerStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.LimitCores
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.IsomorphismExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.ExtensionStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.PlaceTransport

noncomputable section

namespace PadicSections
namespace G
namespace CountableModelAscentProof

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness CountableModels InverseLimitStatements UltralimitFunctionField TypePersistsUnramified

theorem up_of
    (hC1 : ∀ (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F]
      [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
      [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F], UltralimitFunctionField.C1 k1 KK F1 F)
    (hM1 : ConstantExtensionModels.ConstantExtensionRestrictionIso) (hExt : ModelIsomorphismExtension.ExtensionOverModel) : CountableModelAscent := by
  intro F hF U hU n s t hs ht D D' Md Md' S1 P1 ze1 S1' P1' ze1' rh rh' thK1 thL1 th1
    hS hP hS' hP' hz hz' hR hR' hT
  obtain ⟨h1, h2, h3, h4, h5, q, hq⟩ := hT
  obtain ⟨-, hp, hch, -, hl, hl0, -, -, -, -, -, -, hAc, hAa⟩ := D.lay
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hAc', hAa'⟩ := D'.lay
  have hunc : Uncountable (UP U (kS F)) := UltrapowerCountableModels.unc F hF U hU
  have hrng : Set.range (fun c : Md.k1 => thL1 (algebraMap Md.k1 Md.L1 c)) =
      Set.range (algebraMap Md'.k1 Md'.L1) := by
    ext y; constructor
    · rintro ⟨c, rfl⟩; exact ⟨thK1 c, (h1 c).symm⟩
    · rintro ⟨c, rfl⟩; exact ⟨thK1.symm c, by simp only [h1, RingEquiv.apply_symm_apply]⟩
  obtain ⟨thL, hthL, hKr⟩ := UltralimitFunctionField.modelIsomorphismExtends_holds Md.k1 (UP U (kS F)) Md.L1 D.Sf Md'.k1 (UP U (kS F)) Md'.L1 D'.Sf
    Md.model Md'.model Md.cnt Md'.cnt hunc rfl thL1 hrng
  obtain ⟨thK, hthK⟩ := ModelPlaceTransport.kEq thL hKr
  obtain ⟨th, hth, hthj⟩ := hExt Md.k1 (UP U (kS F)) Md.L1 D.Sf Md.A1 D.As Md'.k1 (UP U (kS F))
    Md'.L1 D'.Sf Md'.A1 D'.As Md.model Md'.model Md.clA.1 Md.clA.2 Md'.clA.1 Md'.clA.2
    hAc hAa hAc' hAa' Md.jA Md'.jA Md.jOver Md'.jOver thL1 thL th1 hthL h2
  have hk1 : ∀ c : Md.k1, thK (algebraMap Md.k1 (UP U (kS F)) c) =
      algebraMap Md'.k1 (UP U (kS F)) (thK1 c) := fun c => by
    apply (algebraMap (UP U (kS F)) D'.Sf).injective
    rw [← hthK, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply Md.k1 Md.L1 D.Sf, hthL, h1,
      ← IsScalarTower.algebraMap_apply]
  have hSf : ∀ (x : D.Sf) (x' : D'.Sf), th (algebraMap D.Sf D.As x) = algebraMap D'.Sf D'.As x' →
      x' = thL x := fun x x' hx => (algebraMap D'.Sf D'.As).injective (by rw [← hx, hth])
  have hC1' := (hC1 Md'.k1 (UP U (kS F)) Md'.L1 D'.Sf Md'.model).1
  refine ⟨⟨n, hs, ht, D, D', thK, th, fun c => by rw [hth, hthK], fun x => ?_, fun c => ?_,
    fun a => ?_, by rw [← hz, ← hz', hk1, h5], ⟨q, fun g g' hgg => ?_⟩⟩⟩
  · constructor
    · rintro ⟨y, rfl⟩; exact ⟨thL y, (hth y).symm⟩
    · rintro ⟨y', hy'⟩
      refine ⟨thL.symm y', th.injective ?_⟩
      rw [hth, RingEquiv.apply_symm_apply, hy']
  · intro x x' hx
    rw [hSf x x' hx, ← hS c, ← hS' c]
    exact ModelPlaceTransport.mem_place_iff_of_lies_over hC1' thK thL thL1 hthK hthL (S1 c) (S1' c) (h3 c) _ (Md.he _) _ (Md'.he _) x
  · intro x x' hx
    rw [hSf x x' hx, ← hP a, ← hP' a]
    exact ModelPlaceTransport.mem_place_iff_of_lies_over hC1' thK thL thL1 hthK hthL (P1 a) (P1' a) (h4 a) _ (Md.he _) _ (Md'.he _) x
  · have := hch 0
    have hlp : F.l ≠ F.p := fun h => hl0 0 (by rw [h]; exact CharP.cast_eq_zero _ _)
    have hcp : CharP (UP U (kS F)) F.p := ultraproductAlgClosed_U1c U (kS F) F.p hch
    have hMH : CountableModels.CountableModelHypotheses (UP U (kS F)) D.Sf D.As F.p F.l :=
      ⟨Md.model.2.1, hcp, hp, hl, hlp, Md.model.2.2.2.1, hAc, hAa⟩
    have hMH' : CountableModels.CountableModelHypotheses (UP U (kS F)) D'.Sf D'.As F.p F.l :=
      ⟨Md'.model.2.1, hcp, hp, hl, hlp, Md'.model.2.2.2.1, hAc', hAa'⟩
    have hT : Sst (GeneralLabelSequence F fun i => (s i).i) D.Sf D.pl = Md.e '' Set.range S1 := by
      rw [← Set.range_comp]; exact congrArg Set.range (funext fun c => (hS c).symm)
    have hT' : Sst (GeneralLabelSequence F fun i => (t i).i) D'.Sf D'.pl = Md'.e '' Set.range S1' := by
      rw [← Set.range_comp]; exact congrArg Set.range (funext fun c => (hS' c).symm)
    have hm := (hM1 _ _ _ F.p F.l hMH Md (Set.range S1) _ (Set.finite_range S1) hT).1
    have hm' := (hM1 _ _ _ F.p F.l hMH' Md' (Set.range S1') _ (Set.finite_range S1') hT').1
    have key := hq (rh g) (rh' g') (fun y y' hyy => by
      obtain ⟨Y, hY⟩ := hm y
      obtain ⟨Y', hY'⟩ := hm' y'
      have e1 : ((g Y : twT _ _ _ _ _) : D.As) = Md.jA ((rh g y : twT _ _ _ _ _) : Md.A1) :=
        hR g y Y hY
      have e2 : ((g' Y' : twT _ _ _ _ _) : D'.As) = Md'.jA ((rh' g' y' : twT _ _ _ _ _) : Md'.A1) :=
        hR' g' y' Y' hY'
      have e3 := hgg Y Y' (by rw [hY', hyy, hY, hthj])
      apply Md'.jA.injective
      rw [← e2, e3, e1, hthj])
    simpa using key

end CountableModelAscentProof
end G
end PadicSections

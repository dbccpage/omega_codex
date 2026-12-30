import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.RatioFieldUnion.Part02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.AutomorphismFixedPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.RatioFieldUnion.UnionOfRatioFields
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.Level
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem regular_form_mem_Frm_of_genus_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (hI : DifferentialInjectiveAtEveryPrime p) (hD : DimensionStatementAtEveryPrime p) {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}
    (T : PreAtEveryPrime A) {V : Subgroup X.F} [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hV : IsOpen (V : Set X.F))
    (hVD : V ≤ T.D) (hg : FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) = gVAtEveryPrime X V) {a : T.M V}
    (ha : a ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V))) : (a : T.KK) ∈ T.Frm V := by
  have hm := towerLevel_gV_atEveryPrime hV
  obtain ⟨u, hu, hui⟩ := hD X A V hV
  choose f1 hf1 using fun i => exists_om₃_atEveryPrime hG hO T hV (hu.1 i)
  choose f hf hfw using fun i => om_regular_atEveryPrime hG hO T hV (hu.1 i) (hf1 i)
  have hs := fun c => om_sum₃_atEveryPrime hG hO T hV (hu.1 ⟨0, by omega⟩) hu.1 hf1 c Finset.univ
  have hfi : LinearIndependent (Qb p) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have a1 := congrArg Subtype.val hc
    rw [coe_sum_smul₂_atEveryPrime] at a1
    simp only [hf] at a1
    obtain ⟨a2, a3⟩ := hs c
    rw [a1] at a3
    exact congrFun (hui c fun v hv => hI X A T V hV _ a2 a3 v ⟨hVD hv, hv⟩)
  have := FunctionFieldAdelesRiemannRoch.finiteDimensional_WS (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V))
  have he : Submodule.span (Qb p) (Set.range f) = FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V)) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact hfw i
    · rw [finrank_span_eq_card hfi, Fintype.card_fin]
      exact hg.symm
  have h1 : a ∈ Submodule.span (Qb p) (Set.range f) := he ▸ Submodule.subset_span ha
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h1
  rw [coe_sum_smul₂_atEveryPrime]
  simp only [hf]
  exact ⟨_, hs c⟩

theorem towerProperty_of_riemannHurwitz_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (hI : DifferentialInjectiveAtEveryPrime p) (hD : DimensionStatementAtEveryPrime p) (hR : RiemannHurwitzFormulaAtEveryPrime p) :
    N.TowerPropertyAtEveryPrime p := by
  intro X A T _ hE hg z
  have hT : T.D = ⊤ := by rw [Pre0AtEveryPrime.D, hE, Subgroup.comap_top]
  obtain ⟨V', hV', hz⟩ := (hG X A T.toPre0AtEveryPrime ⊤ isOpen_univ).2.2.2.2.1 z
  obtain ⟨d, hd⟩ := exists_sq_ne_one_atEveryPrime X
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hV'.inter (isOpen_compl_singleton (x := d ^ 2))) ⟨V'.one_mem, hd.symm⟩
  obtain ⟨V, hV, hN, hle, hdV⟩ : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V.Normal ∧ V ≤ V' ∧ d ^ 2 ∉ V :=
    ⟨U.toSubgroup, U.isOpen', U.isNormal', fun v hv => (hU hv).1, fun h => (hU h).2 rfl⟩
  have := (hG X A T.toPre0AtEveryPrime V hV).1
  have hdD : d ∈ T.D := hT ▸ Subgroup.mem_top d
  have hVD : V ≤ T.D := hT ▸ le_top
  have hgV : FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) = gVAtEveryPrime X V := by
    have h1 := hR X A T V hV
    have h2 : 1 ≤ X.g := le_trans one_le_two X.hyp.2.1.1
    rw [hg, hT, top_inf_eq, Subgroup.relIndex_top_right] at h1
    unfold gVAtEveryPrime
    zify [h2]
    linarith
  have h2 : 2 ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) := hgV ▸ towerLevel_gV_atEveryPrime hV
  have hc : FunctionFieldAdelesRiemannRoch.can (Qb p) (T.M V) = ⊤ := (FunctionFieldAdelesRiemannRoch.canonical_map_birational_or_hyperelliptic h2).2.mpr fun hH => by
    obtain ⟨h3, u, hu⟩ := (FunctionFieldAdelesRiemannRoch.canonical_map_birational_or_hyperelliptic h2).1.resolve_left fun h => (FunctionFieldAdelesRiemannRoch.canonical_map_birational_or_hyperelliptic h2).2.mp h hH
    obtain ⟨b, hb⟩ := hyperelliptic_exists_place_fixed_by_sq (fixedFieldAutAtEveryPrime T.toPre0AtEveryPrime hN hdD) (u := u) (by rw [← hu]; exact h3) (by rw [← hu]; exact fun z => map_mem_can _)
    refine hdV (mem_of_fixedFieldAut_fixes_place_atEveryPrime hG T hV hN (T.D.pow_mem hdD 2) b fun z => (hb z).trans (iff_of_eq (congrArg (· ∈ b.1) (Subtype.ext ?_))))
    exact fixedFieldAut_pow_apply_atEveryPrime T.toPre0AtEveryPrime hN hdD 2 z
  have h3 : FunctionFieldAdelesRiemannRoch.can (Qb p) (T.M V) ≤ (T.KY V).comap ((T.M V).val.restrictScalars (Qb p)) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨f, hf, g, hg', rfl⟩
    exact IntermediateField.subset_adjoin _ _
      ⟨f, regular_form_mem_Frm_of_genus_atEveryPrime hG hO hI hD T hV hVD hgV hf, g, regular_form_mem_Frm_of_genus_atEveryPrime hG hO hI hD T hV hVD hgV hg', rfl⟩
  rw [hc] at h3
  exact ⟨V, hV, h3 (IntermediateField.mem_top (x := ⟨z, GA.mem_fixedField_of_le_atEveryPrime T.toPre0AtEveryPrime hle hz⟩))⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase

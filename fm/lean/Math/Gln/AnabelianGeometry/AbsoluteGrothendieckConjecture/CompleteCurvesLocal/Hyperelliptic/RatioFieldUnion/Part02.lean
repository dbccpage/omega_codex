import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.RatioFieldUnion.Part01

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem regular_form_mem_Frm_of_genus (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (hI : DifferentialInjective p) (hD : DimensionStatement p) {X : Base p} {A : Arith X}
    (T : Pre A) {V : Subgroup X.F} [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hV : IsOpen (V : Set X.F))
    (hVD : V ≤ T.D) (hg : FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) = gV X V) {a : T.M V}
    (ha : a ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V))) : (a : T.KK) ∈ T.Frm V := by
  have hm := towerLevel_gV hV
  obtain ⟨u, hu, hui⟩ := hD X A V hV
  choose f1 hf1 using fun i => exists_om₃ hG hO T hV (hu.1 i)
  choose f hf hfw using fun i => om_regular hG hO T hV (hu.1 i) (hf1 i)
  have hs := fun c => om_sum₃ hG hO T hV (hu.1 ⟨0, by omega⟩) hu.1 hf1 c Finset.univ
  have hfi : LinearIndependent (Qb p) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have a1 := congrArg Subtype.val hc
    rw [coe_sum_smul₂] at a1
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
  rw [coe_sum_smul₂]
  simp only [hf]
  exact ⟨_, hs c⟩

theorem towerProperty_of_riemannHurwitz (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (hI : DifferentialInjective p) (hD : DimensionStatement p) (hR : RiemannHurwitzFormula p) :
    N.TowerProperty p := by
  intro X A T _ hE hg z
  have hT : T.D = ⊤ := by rw [Pre0.D, hE, Subgroup.comap_top]
  obtain ⟨V', hV', hz⟩ := (hG X A T.toPre0 ⊤ isOpen_univ).2.2.2.2.1 z
  obtain ⟨d, hd⟩ := hy_ne X
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hV'.inter (isOpen_compl_singleton (x := d))) ⟨V'.one_mem, hd.symm⟩
  obtain ⟨V, hV, hN, hle, hdV⟩ : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V.Normal ∧ V ≤ V' ∧ d ∉ V :=
    ⟨U.toSubgroup, U.isOpen', U.isNormal', fun v hv => (hU hv).1, fun h => (hU h).2 rfl⟩
  have := (hG X A T.toPre0 V hV).1
  have hdD : d ∈ T.D := hT ▸ Subgroup.mem_top d
  have hVD : V ≤ T.D := hT ▸ le_top
  have hgV : FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) = gV X V := by
    have h1 := hR X A T V hV
    have h2 : 1 ≤ X.g := le_trans one_le_two X.hyp.2.1.1
    rw [hg, hT, top_inf_eq, Subgroup.relIndex_top_right] at h1
    unfold gV
    zify [h2]
    linarith
  have h2 : 2 ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) := hgV ▸ towerLevel_gV hV
  have hc : FunctionFieldAdelesRiemannRoch.can (Qb p) (T.M V) = ⊤ := (FunctionFieldAdelesRiemannRoch.canonical_map_birational_or_hyperelliptic h2).2.mpr fun hH => by
    obtain ⟨b, hb⟩ := hyperelliptic_odd_aut_fixes_place (Qb p) (T.M V) _ h2 hH (hy_odd T.toPre0 hV hN hdD)
    exact hdV (mem_of_fixedFieldAut_fixes_place hG T hV hN hdD b hb)
  have h3 : FunctionFieldAdelesRiemannRoch.can (Qb p) (T.M V) ≤ (T.KY V).comap ((T.M V).val.restrictScalars (Qb p)) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨f, hf, g, hg', rfl⟩
    exact IntermediateField.subset_adjoin _ _
      ⟨f, regular_form_mem_Frm_of_genus hG hO hI hD T hV hVD hgV hf, g, regular_form_mem_Frm_of_genus hG hO hI hD T hV hVD hgV hg', rfl⟩
  rw [hc] at h3
  exact ⟨V, hV, h3 (IntermediateField.mem_top (x := ⟨z, GA.mem_fixedField_of_le T.toPre0 hle hz⟩))⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase

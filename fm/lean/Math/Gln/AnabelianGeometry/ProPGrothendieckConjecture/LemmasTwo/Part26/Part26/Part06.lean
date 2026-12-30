import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.UnbranchedTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.LocalCoordinate
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.A
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] (X : Fr p) (O : OpenSubgroup X.P)
theorem two_le_genus₂ : 2 ≤ X.g := by
  obtain ⟨a, b, h, -⟩ := X.sq.2 ⊤ 2 Nat.prime_two
  have e : (⊤ : OpenSubgroup X.P).toSubgroup.index = 1 := Subgroup.index_top
  rw [e] at h
  omega
theorem isGalois_tower_fixedField : IsGalois (fx (Qb p) X.T.af O) X.T.KK := by
  have key : ∀ E F : IntermediateField (Qb p) X.T.KK, E ≤ F → IsGalois E X.T.KK → IsGalois F X.T.KK := fun E F hle hG => by
    let _ : Algebra E F := (inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower E F X.T.KK := IsScalarTower.of_algebraMap_eq fun z => (coe_inclusion hle z).symm
    exact IsGalois.tower_top_of_isGalois E _ _
  exact key _ _ (tower_fixedField_top_le X.T O) (tower_isGalois_fixedField_top X.T)
theorem subfieldAbsoluteValueCondition_fixedField : SubfieldAbsoluteValueCondition p (fx (Qb p) X.T.af O) X.v := by
  obtain ⟨na, vc, -, ⟨⟨m, l, r⟩, -⟩, -⟩ := X.gd
  refine ⟨na, vc, X.x, tower_fixedField_top_le X.T O m, fun c => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b : Qb p, b ^ p = c := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
  have h1 : 1 ≤ X.v (X.x - algebraMap _ _ (b ^ p)) := by
    rw [map_pow]
    exact r _ (IntermediateField.algebraMap_mem _ b)
  have h2 : X.v (X.x - algebraMap _ _ (b ^ p)) ≤ max (X.v X.x) ‖b ^ p‖ := by
    rw [← vc]
    exact H.val_sub_le_max ⟨na, vc⟩ _ _
  rcases le_or_gt ‖b ^ p‖ 1 with h | h
  · rw [max_eq_left h]
    exact le_antisymm (h2.trans (max_le l h)) h1
  · have h3 : ‖b ^ p‖ ≤ max (X.v X.x) (X.v (X.x - algebraMap _ _ (b ^ p))) := by
      rw [← vc]
      simpa using H.val_sub_le_max ⟨na, vc⟩ X.x (X.x - algebraMap _ _ (b ^ p))
    rw [max_eq_right h.le]
    exact le_antisymm (h2.trans (max_le (l.trans h.le) le_rfl)) ((le_max_iff.1 h3).resolve_left (not_le.2 (l.trans_lt h)))
theorem Cv_fixedField_empty : Cv (fx (Qb p) X.T.af O) ∅ := by
  have := isGalois_tower_fixedField X O
  refine ⟨H.fg_fixedField_openSubgroup X O, ?_, ?_, inferInstance, Set.finite_empty⟩
  · exact (AbsoluteGenusZero.N.trdeg_eq_of_isAlgebraic_intermediate _).trans (CurveTowers.T.L.tower_trdeg_eq_one (H.pullbackTower₂ X (.id _) continuous_id Function.injective_id) (H.transcendental_coordinate X))
  · refine eq_bot_iff.2 fun a h => ?_
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (mem_algebraicClosure_iff.1 h).isIntegral))
    exact e ▸ (⊥ : IntermediateField _ _).algebraMap_mem c
theorem generic_fibre_place_unramified {V : ValuationSubring X.T.KK} (pl : IsPlaceTrivialOnConstants (Qb p) V) (y : X.T.KK) : ∃ u ∈ fx (Qb p) X.T.af ⊤, V.valuation y = V.valuation u := by
  by_cases y0 : y = 0
  · exact ⟨0, zero_mem _, by rw [y0]⟩
  let P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) X.T.KK := ⟨V, place_algebraMap_mem pl, pl.1⟩
  obtain ⟨U, hU⟩ := (level_places_extend_and_restrict X.T ⊤ isOpen_univ).2 P
  obtain ⟨_, _, _, -⟩ := X.auxiliaryFullCondition.1
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.exists_isUnif_thm U
  obtain ⟨t0, t1, t2⟩ := isUniformizer_tower_of_isUniformizer_base X.T X.auxiliaryFullCondition P U t hU ht
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes X.T.lin.2 y
  have my := (tower_mem_fixedField_iff X.T N.toSubgroup y).2 hN
  let _ : Algebra (fx (Qb p) X.T.af ⊤) (fx (Qb p) X.T.af N.toSubgroup) := (inclusion (tower_fixedField_top_le X.T _)).toRingHom.toAlgebra
  have key : ∀ (E F : IntermediateField (Qb p) X.T.KK) (hle : E ≤ F),
      @IsScalarTower (Qb p) E F _ (inclusion hle).toRingHom.toAlgebra.toSMul _ := fun E F hle => by
    let _ : Algebra E F := (inclusion hle).toRingHom.toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun c => ((inclusion hle).commutes c).symm
  have : IsScalarTower (Qb p) (fx (Qb p) X.T.af ⊤) (fx (Qb p) X.T.af N.toSubgroup) := key _ _ (tower_fixedField_top_le X.T _)
  have : FiniteDimensional (fx (Qb p) X.T.af ⊤) (fx (Qb p) X.T.af N.toSubgroup) := (tower_finrank_level_eq_index X.T _ N.isOpen).1
  obtain ⟨_, _, _, _, -⟩ := exists_genus_of_finite_extension (L := fx (Qb p) X.T.af N.toSubgroup) X.auxiliaryFullCondition.1
  obtain ⟨U', hU'⟩ := (level_places_extend_and_restrict X.T _ N.isOpen).2 P
  let t' : fx (Qb p) X.T.af N.toSubgroup := ⟨t, tower_fixedField_top_le X.T _ t.2⟩
  have := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_spec U' (t := t') (f := ⟨y, my⟩) ⟨fun o => t0 (congrArg Subtype.val o), (valuation_map_lt_one_iff_of_comap_eq₂ _ hU' _).1 t1, fun w l => (valuation_map_le_iff_of_comap_eq _ hU' _ _).1 (t2 _ ((valuation_map_lt_one_iff_of_comap_eq₂ _ hU' _).2 l))⟩ fun o => y0 (congrArg Subtype.val o)
  rw [← map_zpow₀, ← (valuation_comap_isEquiv_of_comap_eq _ hU').eq_iff, Valuation.comap_apply, Valuation.comap_apply] at this
  exact ⟨t.1 ^ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord U' (⟨y, my⟩ : fx (Qb p) X.T.af N.toSubgroup), zpow_mem t.2 _, this⟩
theorem towerLayersStatement_holds : TowerLayersStatement := fun p _ X O L e => by
  subst e
  refine ⟨Cv_fixedField_empty X O, subfieldAbsoluteValueCondition_fixedField X O, mem_lev X.T X.auxiliaryFullCondition (two_le_genus₂ X) O O.isOpen, isGalois_tower_fixedField X O, fun σ => ?_, tower_mem_fixedField_iff X.T O, fun V pl y => ?_, fun χ h => ?_⟩
  · obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes X.T.lin.2 O.toSubgroup O.isClosed σ.toRingEquiv fun z hz => σ.commutes ⟨z, (tower_mem_fixedField_iff X.T _ z).2 hz⟩
    exact ⟨d, hd, fun a => by rw [e]; rfl⟩
  · obtain ⟨u, m, e⟩ := generic_fibre_place_unramified X pl y
    exact ⟨u, tower_fixedField_top_le X.T O m, e⟩
  · exact CurveTowers.F.exists_ne_zero_resolvent_act_eq_smul X.T O χ (h.isOpen_fiber 1)
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z

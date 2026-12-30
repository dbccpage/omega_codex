import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.LiftRestriction

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem exists_finset_mem_subfield_of_mem_adjoin (x y : K) (hy : y ∈ k⟮x⟯) : ∃ A : Finset k, ∀ F : Subfield K, x ∈ F → (∀ a ∈ A, algebraMap k K a ∈ F) → y ∈ F := by
  classical
  induction hy using adjoin_induction with
  | mem y hy => exact ⟨∅, fun F h _ => (show y = x from hy) ▸ h⟩
  | algebraMap c => exact ⟨{c}, fun F _ h => h c (by simp)⟩
  | add y z _ _ a b =>
    obtain ⟨A, a⟩ := a
    obtain ⟨B, b⟩ := b
    exact ⟨A ∪ B, fun F e h => add_mem (a F e fun c m => h c (by simp [m])) (b F e fun c m => h c (by simp [m]))⟩
  | inv y _ a => exact a.imp fun A a F e h => inv_mem (a F e h)
  | mul y z _ _ a b =>
    obtain ⟨A, a⟩ := a
    obtain ⟨B, b⟩ := b
    exact ⟨A ∪ B, fun F e h => mul_mem (a F e fun c m => h c (by simp [m])) (b F e fun c m => h c (by simp [m]))⟩
theorem exists_finset_isAlgebraic_subfield (x z : K) (hz : IsAlgebraic k⟮x⟯ z) : ∃ A : Finset k, ∀ F : Subfield K, x ∈ F → (∀ a ∈ A, algebraMap k K a ∈ F) → IsAlgebraic F z := by
  classical
  obtain ⟨f, hm, hf⟩ := hz.isIntegral
  choose A H using fun n => exists_finset_mem_subfield_of_mem_adjoin x _ (f.coeff n).2
  refine ⟨f.support.biUnion A, fun F e h => ?_⟩
  obtain ⟨q, hq, -, hq'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap F K)
    (p := f.map (algebraMap k⟮x⟯ K)) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      rw [Polynomial.coeff_map]
      by_cases hn : n ∈ f.support
      · exact ⟨⟨_, H n F e fun a m => h a (Finset.mem_biUnion.2 ⟨n, hn, m⟩)⟩, rfl⟩
      · exact ⟨0, by rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]⟩) (hm.map _)
  exact IsIntegral.isAlgebraic ⟨q, hq', by rw [Polynomial.eval₂_eq_eval_map, hq, ← Polynomial.eval₂_eq_eval_map, hf]⟩
end
theorem fieldOfDefinition_holds : FieldOfDefinitionStatement := by
  intro p _ Y k _ _ _ T hT hι B
  classical
  obtain ⟨x, hxf, hx, ha⟩ := (finiteOrbitsTranscendenceOne_holds k _ T.KK T.af T.lin).2.2 _ hT.1
  have hxf' := (tower_mem_fixedField_top_iff T x).1 hxf
  obtain ⟨s, hs⟩ := gal_fg hT.1
  choose A hA using fun z => exists_finset_isAlgebraic_subfield x z (ha.isAlgebraic z)
  refine ⟨(s ∪ B).biUnion A, fun k0 _ _ _ ι h0 => ?_⟩
  let _ : Algebra k0 T.KK := ((algebraMap k T.KK).comp ι).toAlgebra
  let E' := algebraicClosure k0⟮x⟯ T.KK
  obtain ⟨E, hE, hc⟩ : ∃ E : IntermediateField k0 T.KK, (∀ z, z ∈ E ↔ IsAlgebraic k0⟮x⟯ z) ∧ ∀ z, IsAlgebraic E.toSubfield z → z ∈ E :=
    ⟨E'.restrictScalars k0, fun z => mem_algebraicClosure_iff, fun z hz => mem_algebraicClosure_iff.2 ((show IsAlgebraic E' z from hz).restrictScalars _)⟩
  have hm : ∀ z ∈ s ∪ B, z ∈ E := fun z hz => (hE z).2 (hA z k0⟮x⟯.toSubfield (mem_adjoin_simple_self k0 x) fun a m => by
    obtain ⟨c, rfl⟩ := h0 a (Finset.mem_biUnion.2 ⟨z, hz, m⟩)
    exact k0⟮x⟯.algebraMap_mem c)
  have hst : ∀ d, ∀ z ∈ E, T.af d z ∈ E := fun d z hz => (hE _).2 (isAlgebraic_adjoin_map_of_fixed x (T.af d : T.KK →+* T.KK) (hxf' d) (fun c => ⟨c, T.lin.1 d (ι c)⟩) z ((hE z).1 hz))
  let x0 : E := ⟨x, (hE x).2 (isAlgebraic_algebraMap (⟨x, mem_adjoin_simple_self k0 x⟩ : k0⟮x⟯))⟩
  have ha0 : Algebra.IsAlgebraic k0⟮x0⟯ E := ⟨fun z => isAlgebraic_adjoin_of_algHom E.val x0 z ((hE z.1).1 z.2)⟩
  let J : E →+* T.KK := algebraMap E T.KK
  have hx0 : Transcendental k0 x0 := fun h => hx (h.ringHom_of_comp_eq ι J ι.injective rfl)
  have hg : adjoin k (Set.range J) = ⊤ := by
    let t : Finset E := s.subtype (· ∈ E)
    let M := adjoin k0 ({x0} ∪ (t : Set E))
    obtain ⟨n, hn⟩ := exists_genus_adjoin_insert_finset x0 hx0 ha0 t M rfl
    have hM : M ≤ ((fx k T.af ⊤).toSubfield.comap J).toIntermediateField fun c => (fx k T.af ⊤).algebraMap_mem (ι c) := adjoin_le_iff.2 (by
      rintro w (rfl | hw)
      · exact hxf
      · exact hs.le (subset_adjoin k _ (Finset.mem_subtype.1 hw)))
    let I : M →+* fx k T.af ⊤ := (J.comp (algebraMap M E)).codRestrict _ fun w => hM w.2
    let x1 : M := ⟨x0, subset_adjoin k0 _ (.inl rfl)⟩
    have hI : Cx ι I := constantExtensionLinearDisjoint_holds₂ k0 k ι M _ I x1 (fun _ => rfl) (top_unique fun y _ => (mem_lift y).1 ((by
        rw [lift_adjoin]
        refine hs.ge.trans (adjoin.mono _ _ _ fun w hw => ?_)
        exact ⟨_, ⟨⟨⟨w, hm w (Finset.mem_union_left _ hw)⟩, subset_adjoin k0 _ (.inr (Finset.mem_subtype.2 hw))⟩, rfl⟩, rfl⟩ : fx k T.af ⊤ ≤ lift (adjoin k (Set.range I))) y.2))
      ⟨fun z => isAlgebraic_adjoin_of_algHom M.val x1 z (ha0.isAlgebraic z.1)⟩ fun h => hx (h.algHom (fx k T.af ⊤).val)
    rw [← adjoin_eq_top_of_algebraically_closed_subfield hι T hT ι I hI hn E.toSubfield hc fun m => m.1.2]
    exact congrArg _ Subtype.range_coe
  have hJ : Cx ι J := constantExtensionLinearDisjoint_holds₂ k0 k ι E T.KK J x0 (fun _ => rfl) hg ha0 hx
  obtain ⟨h1, h2, h3, h4⟩ := tower_of_stable_field_constantExtension ι T J hJ (gal_res T.af E hst) (fun _ _ => rfl) x0 hx0 (fun d => Subtype.ext (hxf' d)) ha0
  let T0 : BranchedGaloisCover k0 Y.Q := { KK := E, af := gal_res T.af E hst, lin := h1, inj := h2, curveCondition := h3, ram := h4 }
  have e : T0.Ext ι T J := ⟨hJ.cst, fun _ _ => rfl, hg⟩
  exact ⟨T0, J, e, ((glu_holds₂ k0 k _ ι T0 T0 T T J J e e).2.2.2.2 _).2 hT, fun z hz => ⟨⟨z, hm z (Finset.mem_union_right _ hz)⟩, rfl⟩, exists_lift_restrict_to_subtower hι T hT ι T0 e⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase

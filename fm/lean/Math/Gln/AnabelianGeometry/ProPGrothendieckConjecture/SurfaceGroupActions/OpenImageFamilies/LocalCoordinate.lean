import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Ramification
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField)

theorem valuation_comap_isEquiv_of_comap_eq {A L : Type} [Field A] [Field L] (f : A →+* L) {O : ValuationSubring L} {V : ValuationSubring A}
    (h : O.comap f = V) : (O.valuation.comap f).IsEquiv V.valuation :=
  Valuation.isEquiv_iff_val_le_one.2 fun {x} => by
    rw [Valuation.comap_apply, O.valuation_le_one_iff, V.valuation_le_one_iff, ← h, ValuationSubring.mem_comap]

theorem valuation_map_le_iff_of_comap_eq {A L : Type} [Field A] [Field L] (f : A →+* L) {O : ValuationSubring L} {V : ValuationSubring A}
    (h : O.comap f = V) (a b : A) : O.valuation (f a) ≤ O.valuation (f b) ↔ V.valuation a ≤ V.valuation b :=
  valuation_comap_isEquiv_of_comap_eq f h a b

theorem valuation_map_lt_one_iff_of_comap_eq₂ {A L : Type} [Field A] [Field L] (f : A →+* L) {O : ValuationSubring L} {V : ValuationSubring A}
    (h : O.comap f = V) (a : A) : O.valuation (f a) < 1 ↔ V.valuation a < 1 := by
  rw [← not_le, ← not_le, ← V.valuation.map_one, ← valuation_map_le_iff_of_comap_eq f h, map_one, map_one]

section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {E E' : IntermediateField k L}

theorem place_valuation_lt_one_iff_of_comap_eq₂ {O : Place k L} {V : Place k E} (h : O.1.comap (E.val : E →+* L) = V.1) (a : E) :
    O.1.valuation a.1 < 1 ↔ V.1.valuation a < 1 := valuation_map_lt_one_iff_of_comap_eq₂ _ h a

theorem place_comap_inclusion_eq (hE : E ≤ E') {O : Place k L} {V : Place k E} {V' : Place k E'} (h : O.1.comap (E.val : E →+* L) = V.1)
    (h' : O.1.comap (E'.val : E' →+* L) = V'.1) : V'.1.comap (inclusion hE : E →+* E') = V.1 := by
  rw [← h, ← h']
  rfl

theorem valuation_le_uniformizer_of_lt_one (hE : E ≤ E') {O : Place k L} {V' : Place k E'} (h' : O.1.comap (E'.val : E' →+* L) = V'.1) {t : E}
    (ht : IsUnif V' (inclusion hE t)) {z : L} (hz : z ∈ E') (h : O.1.valuation z < 1) : O.1.valuation z ≤ O.1.valuation t.1 :=
  (valuation_map_le_iff_of_comap_eq _ h' ⟨z, hz⟩ _).2 (ht.2.2 _ ((valuation_map_lt_one_iff_of_comap_eq₂ _ h' ⟨z, hz⟩).1 h))
end

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem neg_ord_le_finrank_adjoin {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
    [IsScalarTower k (RatFunc k) F] {f : F} (hf : Transcendental k f) (V : Place k F) :
    -FunctionFieldAdelesRiemannRoch.ord V f ≤ Module.finrank k⟮f⟯ F := by
  rw [(FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds k F f hf).2]
  refine (le_max_right 0 _).trans (single_le_finsum V (f := fun V : Place k F => max 0 (-FunctionFieldAdelesRiemannRoch.ord V f)) ?_ fun _ => le_max_left _ _)
  refine ((FunctionFieldAdelesRiemannRoch.w63_Ord k F).2.1 f).1.subset fun W hW h => hW ?_
  simp [h]

theorem ord_sub_algebraMap_le_finrank_adjoin {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
    [IsScalarTower k (RatFunc k) F] {f : F} (hf : Transcendental k f) (V : Place k F) (c : k) :
    FunctionFieldAdelesRiemannRoch.ord V (f - algebraMap k F c) ≤ Module.finrank k⟮f⟯ F := by
  have h1 : Transcendental k (f - algebraMap k F c)⁻¹ := fun h => hf (by
    simpa using (IsAlgebraic.inv_iff.1 h).add (isAlgebraic_algebraMap c))
  have h2 := neg_ord_le_finrank_adjoin h1 V
  have h3 : k⟮(f - algebraMap k F c)⁻¹⟯ = k⟮f⟯ := by
    apply le_antisymm <;> rw [adjoin_simple_le_iff]
    · exact inv_mem (sub_mem (mem_adjoin_simple_self k f) (IntermediateField.algebraMap_mem _ c))
    · simpa using add_mem (inv_mem (mem_adjoin_simple_self k (f - algebraMap k F c)⁻¹)) (IntermediateField.algebraMap_mem _ c)
  rwa [FunctionFieldAdelesRiemannRoch.ord_inv, neg_neg, h3] at h2

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q)

omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem level_is_fixed_field_of_subgroup (N : Subgroup Q) : ProfiniteSurfaceGroupLocal.Fix (T.af.comp N.subtype) (fx k T.af N).val := fun z =>
  ⟨fun h => ⟨⟨z, (tower_mem_fixedField_iff T N z).2 fun d hd => h ⟨d, hd⟩⟩, rfl⟩, by
    rintro ⟨m, rfl⟩ f
    exact (tower_mem_fixedField_iff T N _).1 m.2 f f.2⟩

omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem base_level_is_fixed_field : ProfiniteSurfaceGroupLocal.Fix T.af (fx k T.af ⊤).val := fun z =>
  ⟨fun h => ⟨⟨z, (tower_mem_fixedField_top_iff T z).2 h⟩, rfl⟩, by
    rintro ⟨m, rfl⟩ f
    exact (tower_mem_fixedField_top_iff T _).1 m.2 f⟩

theorem level_places_extend_and_restrict (N : Subgroup Q) (hN : IsOpen (N : Set Q)) :
    (∀ V : Place k (fx k T.af N), ∃ O : Place k T.KK, O.1.comap ((fx k T.af N).val : _ →+* T.KK) = V.1) ∧
    ∀ O : Place k T.KK, ∃ V : Place k (fx k T.af N), O.1.comap ((fx k T.af N).val : _ →+* T.KK) = V.1 := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  have hlin : ProfiniteSurfaceGroupLocal.Lin k (T.af.comp N.subtype) :=
    ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩
  obtain ⟨h1, h2, -⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ N T.KK _ _ hlin (level_is_fixed_field_of_subgroup T N)
  exact ⟨h1, h2⟩

theorem level_ord_eq_one_and_isUnif {g : ℕ} (hT : T.IsFreeOnPlacesWithGenus g) (N : Subgroup Q) (hN : IsOpen (N : Set Q)) (V' : Place k (fx k T.af N))
    (V : Place k (fx k T.af ⊤)) (t : fx k T.af ⊤) (h : V'.1.comap (inclusion (tower_fixedField_top_le T N) : _ →+* fx k T.af N) = V.1)
    (ht : IsUnif V t) : FunctionFieldAdelesRiemannRoch.ord V' (inclusion (tower_fixedField_top_le T N) t) = 1 ∧ IsUnif V' (inclusion (tower_fixedField_top_le T N) t) := by
  classical
  let _ : Algebra (fx k T.af ⊤) (fx k T.af N) := (inclusion (tower_fixedField_top_le T N)).toRingHom.toAlgebra
  have : IsScalarTower k (fx k T.af ⊤) (fx k T.af N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx k T.af ⊤) (fx k T.af N) := (tower_finrank_level_eq_index T N hN).1
  have hd : Module.finrank (fx k T.af ⊤) (fx k T.af N) = N.index := (tower_finrank_level_eq_index T N hN).2
  obtain ⟨m, _, _, _, -⟩ := exists_genus_of_finite_extension (L := fx k T.af N) hT.1
  obtain ⟨_, _, _, -⟩ := hT.1
  obtain ⟨h1, h2, h3⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k (fx k T.af ⊤) (fx k T.af N)).2 V t ht
  have hc := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.index_le_ncard_places_over ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (fx k T.af ⊤).val (fx k T.af N).val (inclusion (tower_fixedField_top_le T N)) T.lin (base_level_is_fixed_field T) N ⊥ hN
    (level_is_fixed_field_of_subgroup T N) (fun _ => rfl) inferInstance bot_le V (fun O _ f hf => hT.2 O f hf) h1
  rw [finsum_mem_eq_finite_toFinset_sum _ h1] at h3
  have h4 := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.eq_one_of_sum_eq_of_le_card h1.toFinset _ _ (fun a ha => h2 a (h1.mem_toFinset.1 ha)) h3
    (by rw [hd, ← Set.ncard_eq_toFinset_card _ h1]; exact hc) V' (h1.mem_toFinset.2 h)
  exact ⟨h4, FunctionFieldAdelesRiemannRoch.isUnif_of_ord V' h4⟩

theorem isUniformizer_tower_of_isUniformizer_base {g : ℕ} (hT : T.IsFreeOnPlacesWithGenus g) (O : Place k T.KK) (V : Place k (fx k T.af ⊤)) (t : fx k T.af ⊤)
    (h : O.1.comap ((fx k T.af ⊤).val : _ →+* T.KK) = V.1) (ht : IsUnif V t) : IsUnif O t.1 := by
  refine ⟨fun h0 => ht.1 (ZeroMemClass.coe_eq_zero.1 h0), (place_valuation_lt_one_iff_of_comap_eq₂ h t).2 ht.2.1, fun z hz => ?_⟩
  obtain ⟨N, hN0⟩ : ∃ N : Subgroup Q, ∀ d, d ∈ N ↔ T.af d z = z :=
    ⟨(MulAction.stabilizer (RingAut T.KK) z).comap T.af, fun d => by
      rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, RingAut.smul_def]⟩
  have hN : IsOpen (N : Set Q) := by
    rw [show (N : Set Q) = {d | T.af d z = z} from Set.ext hN0]
    exact T.lin.2 z
  have hz' : z ∈ fx k T.af N := (tower_mem_fixedField_iff T N z).2 fun d hd => (hN0 d).1 hd
  obtain ⟨V', hV'⟩ := (level_places_extend_and_restrict T N hN).2 O
  exact valuation_le_uniformizer_of_lt_one (tower_fixedField_top_le T N) hV' (level_ord_eq_one_and_isUnif T hT N hN V' V t (place_comap_inclusion_eq _ h hV') ht).2 hz' hz
end

end ProPGrothendieck.SurfaceActionWeightCriterion

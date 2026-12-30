import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.LocalCoordinate
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open ProPGrothendieck.SurfaceActionWeightCriterion (level_is_fixed_field_of_subgroup base_level_is_fixed_field place_valuation_lt_one_iff_of_comap_eq₂ level_places_extend_and_restrict valuation_le_uniformizer_of_lt_one place_comap_inclusion_eq exists_openNormalSubgroup_fixes)
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : ProPGrothendieck.BranchedGaloisCover k Q)

omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem k0_tr {D : Derivation k T.KK T.KK} {x : T.KK} (dx : D x ≠ 0) : Transcendental k x := fun h => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
  simp at dx

omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem k0_pos {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) : 0 < relfinrank k⟮x⟯ (fx k T.af ⊤) := by
  let A := fx k T.af ⊤
  let x0 : A := ⟨x, hx⟩
  have ht0 : Transcendental k x0 := fun ha => ht (ha.algHom A.val)
  have hf : FiniteDimensional k⟮x0⟯ A := by
    obtain ⟨g, _, _, _, -⟩ := T.curveCondition
    exact (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds k A _ ht0).1
  have hR : relfinrank k⟮x⟯ A = Module.finrank k⟮x0⟯ A := by
    rw [← relfinrank_top_right, ← relfinrank_map_map _ _ A.val, adjoin_map, Set.image_singleton,
      ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  exact hR ▸ Module.finrank_pos

theorem k0_fin {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) (N : OpenSubgroup Q) (b : k⟮x⟯ ≤ fx k T.af N) :
    FiniteDimensional k⟮x⟯ (extendScalars b) := by
  have a : k⟮x⟯ ≤ fx k T.af ⊤ := adjoin_simple_le_iff.2 hx
  have := (tower_finrank_level_eq_index T _ N.isOpen).1
  refine Module.finite_of_finrank_pos ?_
  rw [← relfinrank_eq_finrank_of_le b, ← relfinrank_mul_relfinrank a (tower_fixedField_top_le T N), relfinrank_eq_finrank_of_le (tower_fixedField_top_le T N)]
  exact mul_pos (k0_pos T hx ht) Module.finrank_pos

theorem k0_lev {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) (N : OpenSubgroup Q) :
    (∀ u ∈ fx k T.af N, IsAlgebraic k⟮x⟯ u) ∧ ∃ z ∈ fx k T.af N, fx k T.af N ≤ k⟮x, z⟯ := by
  have b := (adjoin_simple_le_iff.2 hx).trans (tower_fixedField_top_le T N)
  have := k0_fin T hx ht N b
  refine ⟨fun u m => (Algebra.IsAlgebraic.isAlgebraic (R := k⟮x⟯) (⟨u, m⟩ : extendScalars b)).algHom (extendScalars b).val, ?_⟩
  obtain ⟨z, hz⟩ := Field.exists_primitive_element k⟮x⟯ (extendScalars b)
  have f : extendScalars b = k⟮x⟯⟮z.1⟯ := by rw [← lift_adjoin_simple, hz, lift_top]
  refine ⟨z, z.2, fun u m => ?_⟩
  rw [← adjoin_simple_adjoin_simple]
  exact f.le m

theorem k0_alg {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) : Algebra.IsAlgebraic k⟮x⟯ T.KK :=
  ⟨fun w => (k0_lev T hx ht ⟨(MulAction.stabilizer _ w).comap T.af, T.lin.2 w⟩).1 w ((tower_mem_fixedField_iff T _ w).2 fun _ o => o)⟩

theorem fixedField_openSubgroup_isFunctionField [T2Space Q] (N : OpenSubgroup Q) : ∃ n, IsFunctionFieldOfGenus k (fx k T.af N) n := ((towerGaloisCorrespondence_holds k Q T).2.1 _ N.isOpen).1

theorem exists_conj_valuationSubring_of_eq_on_fixedField [T2Space Q] (N : OpenSubgroup Q) (R R' : ValuationSubring T.KK) (h : ∀ z ∈ fx k T.af N, z ∈ R ↔ z ∈ R') : ∃ d ∈ N, ∀ z, T.af d z ∈ R' ↔ z ∈ R := by
  have key : ∀ E F : IntermediateField k T.KK, E ≤ F → IsGalois E T.KK → (∀ z ∈ F, z ∈ R ↔ z ∈ R') →
      ∃ γ : T.KK ≃+* T.KK, (∀ z ∈ F, γ z = z) ∧ ∀ z, γ z ∈ R' ↔ z ∈ R := by
    intro E F hEF hG h
    let _ : Algebra E F := (inclusion hEF).toRingHom.toAlgebra
    have : IsScalarTower E F T.KK := IsScalarTower.of_algebraMap_eq fun x => (IntermediateField.coe_inclusion hEF x).symm
    have : IsGalois F T.KK := IsGalois.tower_top_of_isGalois E _ _
    obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := F) R R' (SetLike.ext fun z : F => h z z.2)
    exact ⟨γ.toRingEquiv, fun z hz => γ.commutes ⟨z, hz⟩, hγ⟩
  obtain ⟨γ, hc, hγ⟩ := key _ _ (tower_fixedField_top_le T N) (tower_isGalois_fixedField_top T) h
  obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 N.toSubgroup N.isClosed γ fun z hz => hc z ((tower_mem_fixedField_iff T _ z).2 hz)
  exact ⟨d, hd, fun z => by rw [e]; exact hγ z⟩

theorem decomposition_trivial_of_same_restriction {O O' : Place k T.KK} (e : O.1.comap ((fx k T.af ⊤).val : fx k T.af ⊤ →+* T.KK) = O'.1.comap ((fx k T.af ⊤).val : fx k T.af ⊤ →+* T.KK))
    (ur : ∀ d, (∀ a, T.af d a ∈ O.1 ↔ a ∈ O.1) → d = 1) (d : Q) (h : ∀ a, T.af d a ∈ O'.1 ↔ a ∈ O'.1) : d = 1 := by
  obtain ⟨f, hf⟩ := ((ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ Q T.KK _ _ T.lin (base_level_is_fixed_field T)).2.2 O O').1 e
  have := ur (f⁻¹ * d * f) fun a => by
    rw [hf, hf a, ← RingAut.mul_apply, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, map_mul, RingAut.mul_apply, h]
  rwa [mul_assoc, inv_mul_eq_one, right_eq_mul] at this

theorem k0_one (N : Subgroup Q) (hN : IsOpen (N : Set Q)) (V' : Place k (fx k T.af N))
    (V : Place k (fx k T.af ⊤)) (t : fx k T.af ⊤) (h : V'.1.comap (inclusion (tower_fixedField_top_le T N) : _ →+* fx k T.af N) = V.1)
    (ht : IsUnif V t) (O : Place k T.KK) (hO : O.1.comap ((fx k T.af ⊤).val : _ →+* T.KK) = V.1) (ur : ∀ d, (∀ a, T.af d a ∈ O.1 ↔ a ∈ O.1) → d = 1) :
    FunctionFieldAdelesRiemannRoch.ord V' (inclusion (tower_fixedField_top_le T N) t) = 1 ∧ IsUnif V' (inclusion (tower_fixedField_top_le T N) t) := by
  classical
  let _ : Algebra (fx k T.af ⊤) (fx k T.af N) := (inclusion (tower_fixedField_top_le T N)).toRingHom.toAlgebra
  have : IsScalarTower k (fx k T.af ⊤) (fx k T.af N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx k T.af ⊤) (fx k T.af N) := (tower_finrank_level_eq_index T N hN).1
  have hd : Module.finrank (fx k T.af ⊤) (fx k T.af N) = N.index := (tower_finrank_level_eq_index T N hN).2
  obtain ⟨g, hT⟩ := T.curveCondition
  obtain ⟨m, _, _, _, -⟩ := exists_genus_of_finite_extension (L := fx k T.af N) hT
  obtain ⟨_, _, _, -⟩ := hT
  obtain ⟨h1, h2, h3⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k (fx k T.af ⊤) (fx k T.af N)).2 V t ht
  have hc := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.index_le_ncard_places_over ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (fx k T.af ⊤).val (fx k T.af N).val (inclusion (tower_fixedField_top_le T N)) T.lin (base_level_is_fixed_field T) N ⊥ hN
    (level_is_fixed_field_of_subgroup T N) (fun _ => rfl) inferInstance bot_le V (fun O' e f hf => decomposition_trivial_of_same_restriction T (hO.trans e.symm) ur f fun a => (hf a).symm) h1
  rw [finsum_mem_eq_finite_toFinset_sum _ h1] at h3
  have h4 := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.eq_one_of_sum_eq_of_le_card h1.toFinset _ _ (fun a ha => h2 a (h1.mem_toFinset.1 ha)) h3
    (by rw [hd, ← Set.ncard_eq_toFinset_card _ h1]; exact hc) V' (h1.mem_toFinset.2 h)
  exact ⟨h4, FunctionFieldAdelesRiemannRoch.isUnif_of_ord V' h4⟩

theorem k0_unif (O : Place k T.KK) (ur : ∀ d, (∀ a, T.af d a ∈ O.1 ↔ a ∈ O.1) → d = 1) (V : Place k (fx k T.af ⊤)) (t : fx k T.af ⊤)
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
  exact valuation_le_uniformizer_of_lt_one (tower_fixedField_top_le T N) hV' (k0_one T N hN V' V t (place_comap_inclusion_eq _ h hV') ht O h ur).2 hz' hz
end ProPGrothendieck.CurveTowers.A.P

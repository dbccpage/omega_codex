import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.UnbranchedTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PullbackOfForms

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  {L : Type} [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

theorem derivation_eq_differential_div_of_apply_eq_one (D : Derivation k L L) {t : F} (ht : D (algebraMap F L t) = 1) (a : F) :
    dx k F t ≠ 0 ∧ D (algebraMap F L a) = algebraMap F L (dx k F a / dx k F t) := by
  set c := D (algebraMap F L (algebraMap (RatFunc k) F RatFunc.X))
  let E : Derivation k F L := D.compAlgebraMap F - (LinearMap.toSpanSingleton F L c).compDer (dx k F)
  have hD : ∀ b : F, E b = D (algebraMap F L b) - algebraMap F L (dx k F b) * c := fun b => by
    simp [E, Algebra.smul_def]
  have hx : dx k F (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
    rw [extendsRatFuncDeriv_dx, ratDeriv_X_eq_one, map_one]
  have h : ∀ b, D (algebraMap F L b) = algebraMap F L (dx k F b) * c := fun b => by
    have := derivation_eq_zero_of_apply_X_eq_zero E (by rw [hD, hx, map_one, one_mul, sub_self]) b
    rwa [hD, sub_eq_zero] at this
  have h1 := h t
  rw [ht] at h1
  have h0 : dx k F t ≠ 0 := fun e => by simp [e] at h1
  refine ⟨h0, ?_⟩
  rw [h a, map_div₀, eq_div_iff ((map_ne_zero _).2 h0), mul_assoc, mul_comm c, ← h1, mul_one]

theorem exists_eq_mul_derivation_iff_order_nonneg [Algebra.IsAlgebraic F L] (D : Derivation k L L) {t : F} (ht : D (algebraMap F L t) = 1) (f : F)
    (P : Place k L) (V : Place k F) (hV : P.1.comap (algebraMap F L) = V.1) :
    (∃ u ∈ P.1, ∃ v ∈ P.1, algebraMap F L f = v * D u) ↔ 0 ≤ formOrder₂ V (f * dx k F t) := by
  obtain ⟨s, hs⟩ := exists_isUnif_thm V
  have h0 := (derivation_eq_differential_div_of_apply_eq_one D ht 0).1
  constructor
  · rintro ⟨u, hu, v, hv, e⟩
    by_cases hf : f = 0
    · rw [hf, zero_mul, ordw_zero_eq_zero]
    have : FiniteDimensional F F⟮u, v⟯ := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    obtain ⟨m, _, _, _, -⟩ := exists_genus_of_finite_extension (k := k) (M := F) (L := F⟮u, v⟯) ⟨_, inferInstance, inferInstance, rfl⟩
    let u' : F⟮u, v⟯ := ⟨u, IntermediateField.subset_adjoin _ _ (by simp)⟩
    let v' : F⟮u, v⟯ := ⟨v, IntermediateField.subset_adjoin _ _ (by simp)⟩
    let W : Place k F⟮u, v⟯ := ⟨P.1.comap (algebraMap _ L), fun c => P.2.1 c, fun h => V.2.2 (top_le_iff.1 fun z _ => by
      have : algebraMap F F⟮u, v⟯ z ∈ P.1.comap (algebraMap F⟮u, v⟯ L) := h ▸ trivial
      rw [← hV]
      exact this)⟩
    have hW : W.1.comap (algebraMap F F⟮u, v⟯) = V.1 := hV ▸ rfl
    have : IsScalarTower k F⟮u, v⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨h1, h2⟩ := derivation_eq_differential_div_of_apply_eq_one (F := F⟮u, v⟯) D (t := algebraMap F _ t) ht u'
    have h3 : algebraMap F F⟮u, v⟯ f * dx k _ (algebraMap F F⟮u, v⟯ t) = v' * dx k _ u' := by
      rw [← eq_div_iff h1, mul_div_assoc]
      apply (algebraMap F⟮u, v⟯ L).injective
      rw [map_mul, ← h2]
      exact e
    have h4 := mul_ne_zero ((map_ne_zero (algebraMap F F⟮u, v⟯)).2 hf) h1
    rw [h3] at h4
    have h5 := ordw_mul_eq_ord_add_ordw W (left_ne_zero_of_mul h4) (right_ne_zero_of_mul h4)
    have h6 := ordw_dx_nonneg_of_mem W (f := u') hu
    have h7 := (mem_iff_ord W v').1 hv
    have h8 := formOrder_pullback hW hs (mul_ne_zero hf h0)
    rw [map_mul, mul_assoc, ← dx_algebraMap_chain_rule₂, h3] at h8
    have h9 := ((fund (k := k) (F := F) F⟮u, v⟯).2 V s hs).2.1 W hW
    by_contra hn
    nlinarith
  · intro h
    rw [ordw_eq_ord_div_dx_uniformizer V hs, ← mem_iff_ord, ← hV] at h
    have h1 : s ∈ V.1 := V.1.valuation_le_one_iff s |>.1 hs.2.1.le
    rw [← hV] at h1
    refine ⟨_, h1, _, h, ?_⟩
    rw [(derivation_eq_differential_div_of_apply_eq_one D ht s).2, ← map_mul]
    congr 1
    have := dx_ne_zero_of_uniformiser V hs
    field_simp

theorem finrank_add_two_le_genus_of_regular_form {f t : F} (h0 : dx k F t ≠ 0) (hf : f * dx k F t ∈ WW (0 : Dv k F)) (hT : Transcendental k f) :
    Module.finrank k⟮f⟯ F + 2 ≤ 2 * gen k F + 2 * Module.finrank k⟮t⟯ F := by
  have hf0 : f ≠ 0 := fun e => hT (e ▸ isAlgebraic_zero)
  have ht : Transcendental k t := fun h => by
    obtain ⟨c, rfl⟩ := const_of_algebraic h
    exact h0 (Derivation.map_algebraMap _ c)
  have h1 : poleDivisor₆ k f ≤ dw k (dx k F t) + poleDivisor₆ k t + poleDivisor₆ k t := fun V => by
    have a1 : 0 ≤ formOrder₂ V (f * dx k F t) := hf.resolve_left (mul_ne_zero hf0 h0) V
    rw [ordw_mul_eq_ord_add_ordw V hf0 h0] at a1
    show max 0 (-ord V f) ≤ formOrder₂ V (dx k F t) + max 0 (-ord V t) + max 0 (-ord V t)
    by_cases a2 : 0 ≤ ord V t
    · have := ordw_dx_nonneg_of_mem V ((mem_iff_ord V t).2 a2)
      omega
    · have := (ordw_dx_eq_ord_sub_one V (f := t) (by omega)).2
      omega
  have h2 := deg_mono h1
  rw [deg_add, deg_add, deg_form_divisor_eq_two_genus_sub_two h0, deg_poleDivisor, deg_poleDivisor, ← (poleDivisorDegree_holds₂ f hT).2, ← (poleDivisorDegree_holds₂ t ht).2] at h2
  omega
end

theorem relfinrank_adjoin_simple_eq_finrank {k L : Type} [Field k] [Field L] [Algebra k L] (M : IntermediateField k L) (f : M) :
    IntermediateField.relfinrank k⟮f.1⟯ M = Module.finrank k⟮f⟯ M := by
  rw [← IntermediateField.relfinrank_top_right, ← IntermediateField.relfinrank_map_map _ _ M.val,
    IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  simp

variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q) (N : Subgroup Q)

theorem isAlgebraic_level_tower : Algebra.IsAlgebraic (fx k T.af N) T.KK := ⟨fun z => by
  let _ : Algebra (fx k T.af ⊤) (fx k T.af N) := (IntermediateField.inclusion (tower_fixedField_top_le T N)).toRingHom.toAlgebra
  have : IsScalarTower (fx k T.af ⊤) (fx k T.af N) T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (isIntegral_fixedField_of_linear_action k Q T.KK T.af T.lin z).tower_top.isAlgebraic⟩

theorem exists_place_above_and_below_level (hN : IsOpen (N : Set Q)) : (∀ V : Place k (fx k T.af N), ∃ O : Place k T.KK, O.1.comap (algebraMap _ _) = V.1) ∧
    ∀ O : Place k T.KK, ∃ V : Place k (fx k T.af N), O.1.comap (algebraMap _ _) = V.1 := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  obtain ⟨h1, h2, -⟩ := ProfiniteSurfaceGroupLocal.place_orbits_holds k (fx k T.af N) N T.KK (T.af.comp N.subtype) (fx k T.af N).val
    ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩
    fun z => ⟨fun h => ⟨⟨z, (tower_mem_fixedField_iff T N z).2 fun d hd => h ⟨d, hd⟩⟩, rfl⟩, fun ⟨m, hm⟩ d => hm ▸ (tower_mem_fixedField_iff T N _).1 m.2 d.1 d.2⟩
  exact ⟨h1, h2⟩

variable {G : Type} [Group G] (r : Q →* G) {h : ℕ} (ω : Fin h → T.KK)

theorem mem_span_iff_mul_differential_regular {t : T.KK} (hr : IsOpen (r.ker : Set Q)) (hc : SpansRegularForms T r ω t) [Algebra (RatFunc k) (fx k T.af r.ker)]
    [FiniteDimensional (RatFunc k) (fx k T.af r.ker)] [IsScalarTower k (RatFunc k) (fx k T.af r.ker)] :
    dx k (fx k T.af r.ker) ⟨t, tower_fixedField_top_le T _ hc.1⟩ ≠ 0 ∧ (∀ i, ω i ∈ fx k T.af r.ker) ∧ ∀ f : fx k T.af r.ker,
      f.1 ∈ Submodule.span k (Set.range ω) ↔ f * dx k _ ⟨t, tower_fixedField_top_le T _ hc.1⟩ ∈ WW (0 : Dv k (fx k T.af r.ker)) := by
  obtain ⟨h0, D, h1, h2⟩ := hc
  have := isAlgebraic_level_tower T r.ker
  obtain ⟨h3, h4⟩ := exists_place_above_and_below_level T r.ker hr
  refine ⟨(derivation_eq_differential_div_of_apply_eq_one (F := fx k T.af r.ker) D (t := ⟨t, tower_fixedField_top_le T _ h0⟩) h1 0).1, fun i => ((h2 _).1 (Submodule.subset_span ⟨i, rfl⟩)).1, fun f => (h2 _).trans
    ⟨fun h => Or.inr fun V => ?_, fun h => ⟨f.2, fun P => ?_⟩⟩⟩
  · obtain ⟨O, hO⟩ := h3 V
    have := (exists_eq_mul_derivation_iff_order_nonneg (F := fx k T.af r.ker) D (t := ⟨t, tower_fixedField_top_le T _ h0⟩) h1 f O V hO).1 (h.2 O)
    rw [Finsupp.zero_apply]
    exact this
  · obtain ⟨V, hV⟩ := h4 P
    refine (exists_eq_mul_derivation_iff_order_nonneg (F := fx k T.af r.ker) D (t := ⟨t, tower_fixedField_top_le T _ h0⟩) h1 f P V hV).2 ?_
    rcases h with h | h
    · rw [h, ordw_zero_eq_zero]
    · exact h V

theorem linearSystem_mem_level_and_degree_le {t : T.KK} (hr : IsOpen (r.ker : Set Q)) (hc : SpansRegularForms T r ω t) {n : ℕ} (hn : IsFunctionFieldOfGenus k (fx k T.af r.ker) n) (i : Fin h) :
    ω i ∈ fx k T.af r.ker ∧ ((∃ c, algebraMap k _ c = ω i) ∨ dN k T.af r.ker (ω i) ≤ 2 * n + 2 * dN k T.af r.ker t) := by
  obtain ⟨_, _, _, rfl⟩ := hn
  obtain ⟨h0, h1, h2⟩ := mem_span_iff_mul_differential_regular T r ω hr hc
  refine ⟨h1 i, ?_⟩
  by_cases ha : IsAlgebraic k (⟨ω i, h1 i⟩ : fx k T.af r.ker)
  · obtain ⟨c, e⟩ := const_of_algebraic ha
    exact Or.inl ⟨c, (congrArg Subtype.val e).symm⟩
  · have := finrank_add_two_le_genus_of_regular_form h0 ((h2 ⟨ω i, h1 i⟩).1 (Submodule.subset_span ⟨i, rfl⟩)) ha
    rw [← relfinrank_adjoin_simple_eq_finrank, ← relfinrank_adjoin_simple_eq_finrank] at this
    exact Or.inr (le_trans (Nat.le_add_right _ 2) this)
end ProPGrothendieck.SurfaceActionLimitTower.C

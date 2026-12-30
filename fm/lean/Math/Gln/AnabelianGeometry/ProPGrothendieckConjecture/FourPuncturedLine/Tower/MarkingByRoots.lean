import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.UnramifiedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EqualGenusRamification
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ExtensionAndLimit

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField)
section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem place_valuation_const_eq_one₃ (P : Place k L) {c : k} (h : c ≠ 0) : P.1.valuation (algebraMap k L c) = 1 :=
  le_antisymm ((P.1.valuation_le_one_iff _).2 (P.2.1 c)) (not_lt.1 fun e => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 e).elim
    (fun e => h ((map_eq_zero _).1 e)) fun e => e (map_inv₀ (algebraMap k L) c ▸ P.2.1 _))
theorem exists_valuation_aeval_eq_pow₃ (t : L) {q : k[X]} (h : q ≠ 0) : ∃ e : ℕ, ∀ P : Place k L, P.1.valuation t < 1 → P.1.valuation (aeval t q) = P.1.valuation t ^ e := by
  obtain ⟨r, e, d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q h 0
  refine ⟨q.rootMultiplicity 0, fun P m => ?_⟩
  have a : aeval t (divX r) ∈ P.1 := by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by
      rw [Algebra.smul_def]; exact mul_mem (P.2.1 _) (pow_mem ((P.1.valuation_le_one_iff _).1 m.le) _)
  have c := place_valuation_const_eq_one₃ P (c := r.coeff 0) fun e => d (by simpa [X_dvd_iff] using e)
  have b : P.1.valuation (aeval t r) = 1 := by
    rw [← X_mul_divX_add r, map_add, aeval_C, P.1.valuation.map_add_eq_of_lt_right, c]
    rw [c, map_mul, aeval_X, map_mul]
    exact (mul_le_of_le_one_right' ((P.1.valuation_le_one_iff _).2 a)).trans_lt m
  conv_lhs => rw [e]
  simp [b]
theorem exists_valuation_eq_zpow₂ {t z : L} (t0 : t ≠ 0) (m : z ∈ k⟮t⟯) (h : z ≠ 0) : ∃ e : ℤ, ∀ P : Place k L, P.1.valuation t < 1 → P.1.valuation z = P.1.valuation t ^ e := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k z).1 m
  obtain ⟨e1, e2⟩ := div_ne_zero_iff.1 h
  obtain ⟨u, hu⟩ := exists_valuation_aeval_eq_pow₃ t (q := r) (by rintro rfl; simp at e1)
  obtain ⟨v, hv⟩ := exists_valuation_aeval_eq_pow₃ t (q := s) (by rintro rfl; simp at e2)
  exact ⟨u - v, fun P o => by rw [map_div₀, hu P o, hv P o, zpow_sub₀ ((_root_.map_ne_zero _).2 t0), zpow_natCast, zpow_natCast]⟩
theorem mem_place_iff_of_mem_adjoin₂ {t z : L} (t0 : t ≠ 0) (m : z ∈ k⟮t⟯) {P P' : Place k L} (a : P.1.valuation t < 1) (b : P'.1.valuation t < 1) : z ∈ P.1 ↔ z ∈ P'.1 := by
  by_cases h : z = 0
  · simp [h]
  obtain ⟨e, he⟩ := exists_valuation_eq_zpow₂ t0 m h
  rw [← P.1.valuation_le_one_iff, ← P'.1.valuation_le_one_iff, he P a, he P' b, zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 t0)) a,
    zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 t0)) b]
theorem valuation_le_uniformizer {t z : L} (t0 : t ≠ 0) (m : z ∈ k⟮t⟯) {P : Place k L} (a : P.1.valuation t < 1) (b : P.1.valuation z < 1) : P.1.valuation z ≤ P.1.valuation t := by
  by_cases h : z = 0
  · simp [h]
  obtain ⟨e, he⟩ := exists_valuation_eq_zpow₂ t0 m h
  have c := zero_lt_iff.2 ((_root_.map_ne_zero P.1.valuation).2 t0)
  rw [he P a, zpow_lt_one_iff_right_of_lt_one₀ c a] at b
  rw [he P a]
  simpa using zpow_le_zpow_right_of_le_one₀ c a.le (show 1 ≤ e from b)
theorem adjoin_sub_algebraMap₂ (u : L) (a : k) : k⟮u - algebraMap k L a⟯ = k⟮u⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (mem_adjoin_simple_self k u) (IntermediateField.algebraMap_mem _ a)
  · simpa using add_mem (mem_adjoin_simple_self k (u - algebraMap k L a)) (IntermediateField.algebraMap_mem _ a)
theorem cu_eq_sub_of_ne_two (u : L) (x : k) (i : Fin 4) (h : i ≠ 2) : ∃ a ∈ ({0, 1, x} : Set k), cu u (algebraMap k L x) i = u - algebraMap k L a := by
  fin_cases i
  · exact ⟨0, by simp, by simp [cu]⟩
  · exact ⟨1, by simp, by simp [cu]⟩
  · exact absurd rfl h
  · exact ⟨x, by simp, rfl⟩
theorem adjoin_cuspCoordinate_eq_and_ne_zero {u : L} (hu : Transcendental k u) (x : k) (i : Fin 4) : k⟮cu u (algebraMap k L x) i⟯ = k⟮u⟯ ∧ cu u (algebraMap k L x) i ≠ 0 := by
  by_cases h : i = 2
  · subst h
    refine ⟨?_, inv_ne_zero fun e => hu (e ▸ isAlgebraic_zero)⟩
    apply le_antisymm <;> rw [adjoin_simple_le_iff]
    · exact inv_mem (mem_adjoin_simple_self k u)
    · exact inv_mem_iff.1 (mem_adjoin_simple_self k u⁻¹)
  · obtain ⟨a, -, e⟩ := cu_eq_sub_of_ne_two u x i h
    rw [e]
    exact ⟨adjoin_sub_algebraMap₂ u a, fun e => hu (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)⟩
theorem deg_eq_one_iff_mem_adjoin (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] L) : M.deg = 1 ↔ ∀ f, i f ∈ k⟮i M.x⟯ := by
  have e : ∀ p : k[X], i (algebraMap (RatFunc k) M.F (algebraMap k[X] (RatFunc k) p)) = aeval (i M.x) p := fun p => by
    rw [aeval_algHom_apply, CoordinatisedFunctionField.x, aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  rw [CoordinatisedFunctionField.deg, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  refine ⟨fun h f => ?_, fun h => ⟨(algebraMap (RatFunc k) M.F).injective, fun f => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := h.2 f
    exact (mem_adjoin_simple_iff k _).2 ⟨r.num, r.denom, by rw [← e, ← e, ← map_div₀, ← map_div₀, RatFunc.num_div_denom]⟩
  · obtain ⟨r, s, c⟩ := (mem_adjoin_simple_iff k _).1 (h f)
    rw [← e, ← e, ← map_div₀, ← map_div₀] at c
    exact ⟨_, (i.injective c).symm⟩
variable {Q : Type} [Group Q] {af : Q →* RingAut L} {A B C : Place k L} {f g : Q}
theorem movesPlace_mul₃ (a : ProfiniteSurfaceGroupLocal.MapsPlaceTo af f A B) (b : ProfiniteSurfaceGroupLocal.MapsPlaceTo af g B C) : ProfiniteSurfaceGroupLocal.MapsPlaceTo af (g * f) A C := fun z => by rw [gal_mul, ← b, ← a]
theorem movesPlace_inv₃ (a : ProfiniteSurfaceGroupLocal.MapsPlaceTo af f A B) : ProfiniteSurfaceGroupLocal.MapsPlaceTo af f⁻¹ B A := fun z => by rw [a, gal_inv']
theorem valuation_lt_one_iff_of_movesPlace (a : ProfiniteSurfaceGroupLocal.MapsPlaceTo af f A B) (z : L) : B.1.valuation (af f z) < 1 ↔ A.1.valuation z < 1 :=
  valuation_map_lt_one_iff_of_mem_iff₂ (e := (af f : L →+* L)) (fun z => (a z).symm) z
end
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (T : BranchedGaloisCover k Q)
theorem exists_residue_constant (O : Place k T.KK) {z : T.KK} (m : z ∈ O.1) : ∃ c, O.1.valuation (z - algebraMap k _ c) < 1 := by
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes T.lin.2 z
  obtain ⟨V, hV⟩ := (level_places_extend_and_restrict T _ N.isOpen).2 O
  obtain ⟨_, _, _, _, -⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 _ N.isOpen).1
  let M : CoordinatisedFunctionField k := { F := fx k T.af N.toSubgroup }
  exact ⟨_, (place_valuation_lt_one_iff_of_comap_eq₂ hV _).2 (NodalCurveReduction.valuation_sub_ev_lt_one (M := M) V (f := ⟨z, (tower_mem_fixedField_iff T _ z).2 hN⟩) (hV ▸ m))⟩
theorem valuation_pow_ne_one_of_eigenvalue_ne_one {O : Place k T.KK} {d : Q} (h : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O) {y : T.KK} {ζ : k} (z1 : ζ ≠ 1) (e : T.af d y = ζ • y) {n : ℕ} (n0 : n ≠ 0) : O.1.valuation (y ^ n) ≠ 1 := fun o => by
  rw [map_pow, pow_eq_one_iff_of_nonneg zero_le n0] at o
  obtain ⟨c, a⟩ := exists_residue_constant T O ((O.1.valuation_le_one_iff y).1 o.le)
  have b := O.1.valuation.map_sub_lt ((valuation_lt_one_iff_of_movesPlace h _).2 a) a
  rw [map_sub (T.af d), T.lin.1, e, sub_sub_sub_cancel_right, Algebra.smul_def, ← sub_one_mul, ← map_one (algebraMap k T.KK), ← map_sub (algebraMap k T.KK), map_mul, o, place_valuation_const_eq_one₃ O (sub_ne_zero.2 z1)] at b
  simp at b
theorem rootMarking_key {u : T.KK} {x ζ : k} {c : Fin 4 → Q} (hc : c 0 * c 1 * c 2 * c 3 = 1) (z1 : ζ ≠ 1) {n : ℕ} (n0 : n ≠ 0) {y : Fin 4 → T.KK}
    (hy : ∀ i ≠ 2, y i ^ n = cu u (algebraMap k _ x) i ∧ ∀ l ≠ 2, T.af (c l) (y i) = if l = i then ζ • y i else y i) (O : Place k T.KK) (i : Fin 4) (h : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af (c i) O O) :
    O.1.valuation (cu u (algebraMap k _ x) i) < 1 := by
  have sm (d) (w : T.KK) : T.af d (ζ • w) = ζ • T.af d w := by rw [Algebra.smul_def, Algebra.smul_def, map_mul, T.lin.1]
  by_cases i2 : i = 2
  · subst i2
    have e : (c 2)⁻¹ = c 3 * (c 0 * c 1) := by rw [eq_inv_of_mul_eq_one_right hc]; group
    have h' := movesPlace_inv₃ h
    have a := valuation_pow_ne_one_of_eigenvalue_ne_one T h' z1 (y := y 0) (by rw [e, gal_mul, gal_mul]; simp [(hy 0 (by decide)).2, sm]) n0
    have b := valuation_pow_ne_one_of_eigenvalue_ne_one T h' z1 (y := y 1) (by rw [e, gal_mul, gal_mul]; simp [(hy 1 (by decide)).2, sm]) n0
    rw [(hy _ (by decide)).1] at a b
    change O.1.valuation u ≠ 1 at a
    change O.1.valuation (u - 1) ≠ 1 at b
    change O.1.valuation u⁻¹ < 1
    rw [map_inv₀]
    refine inv_lt_one_of_one_lt₀ (a.lt_or_gt.resolve_left fun o => b ?_)
    rw [O.1.valuation.map_sub_swap, O.1.valuation.map_one_sub_of_lt o]
  · obtain ⟨l, l2, li⟩ : ∃ l, l ≠ 2 ∧ i ≠ l := by clear h; revert i; decide
    have a := valuation_pow_ne_one_of_eigenvalue_ne_one T h z1 (y := y i) (by simp [(hy i i2).2 i i2]) n0
    have b := valuation_pow_ne_one_of_eigenvalue_ne_one T h z1 (y := y i / y l) (by simp [(hy i i2).2 i i2, (hy l l2).2 i i2, li, smul_div_assoc]) n0
    rw [div_pow, (hy _ i2).1, (hy _ l2).1] at b
    rw [(hy _ i2).1] at a
    obtain ⟨s, -, e⟩ := cu_eq_sub_of_ne_two u x i i2
    obtain ⟨t, -, e'⟩ := cu_eq_sub_of_ne_two u x l l2
    refine a.lt_or_gt.resolve_right fun o => b ?_
    rw [e', show u - algebraMap k _ t = cu u (algebraMap k _ x) i + algebraMap k _ (s - t) by rw [e, map_sub]; ring, map_div₀,
      O.1.valuation.map_add_eq_of_lt_left (((O.1.valuation_le_one_iff _).2 (O.2.1 _)).trans_lt o), div_self (one_pos.trans o).ne']
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem tower_action_cuspCoordinate {u : T.KK} (hu : Transcendental k u) (e : k⟮u⟯ = fx k T.af ⊤) (x : k) (i : Fin 4) (f : Q) : T.af f (cu u (algebraMap k _ x) i) = cu u (algebraMap k _ x) i :=
  (tower_mem_fixedField_top_iff T _).1 (e ▸ (adjoin_cuspCoordinate_eq_and_ne_zero hu x i).1 ▸ mem_adjoin_simple_self k _) f
omit [TotallyDisconnectedSpace Q] in
theorem exists_pn_valuation_cu_lt_one {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] (T' : BranchedGaloisCover k' Q) {u : T.KK} {x : k} {c : Fin 4 → Q} (hu : Transcendental k u) (e : k⟮u⟯ = fx k T.af ⊤)
    (key : ∀ (O : Place k T.KK) i, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af (c i) O O → O.1.valuation (cu u (algebraMap k _ x) i) < 1) {P'} (hP : MarkedSurfaceGroups.IsRamifiedOnlyAtMarks T' c P') (hS : TowerLevels₃.PlaceStabilizers k T.af = TowerLevels₃.PlaceStabilizers k' T'.af) :
    ∃ P, MarkedSurfaceGroups.IsRamifiedOnlyAtMarks T c P ∧ ∀ i, (P i).1.valuation (cu u (algebraMap k _ x) i) < 1 := by
  choose P h using fun i => (hS.ge ⟨P' i, rfl⟩ : _ ∈ TowerLevels₃.PlaceStabilizers k T.af)
  have h1 (i d) : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d (P i) (P i) ↔ d ∈ ProcyclicUniformWeights.Cyc (c i) := (Set.ext_iff.1 (h i) d).symm.trans (hP.1 i d)
  have h2 (i) : c i ∈ ProcyclicUniformWeights.Cyc (c i) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have h3 (i) := key _ i ((h1 i _).2 (h2 i))
  refine ⟨P, ⟨h1, fun O d d1 m => ?_⟩, h3⟩
  obtain ⟨O', o⟩ : _ ∈ TowerLevels₃.PlaceStabilizers k' T'.af := hS.le ⟨O, rfl⟩
  obtain ⟨i, f, a⟩ := hP.2 O' d d1 ((Set.ext_iff.1 o d).1 m)
  have b : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af _ O O := (Set.ext_iff.1 o _).2 (movesPlace_mul₃ (movesPlace_mul₃ (movesPlace_inv₃ a) ((hP.1 i _).2 (h2 i))) a)
  let := TowerLevels₃.placeAction₂ T.af T.lin.1
  have s : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f (f⁻¹ • O) O := (TowerLevels₃.moves_place_iff _ T.lin.1 _ _ _).2 (smul_inv_smul f O)
  have t := movesPlace_mul₃ (movesPlace_mul₃ s b) (movesPlace_inv₃ s)
  rw [show f⁻¹ * (f * (c i * f⁻¹) * f) = c i by group] at t
  have v := (valuation_lt_one_iff_of_movesPlace s _).2 (key _ i t)
  rw [tower_action_cuspCoordinate T hu e] at v
  exact ⟨i, ((ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ Q T.KK _ _ T.lin (base_level_is_fixed_field T)).2.2 _ _).1 (SetLike.ext fun z =>
    mem_place_iff_of_mem_adjoin₂ (adjoin_cuspCoordinate_eq_and_ne_zero hu x i).2 (z := z.1) ((adjoin_cuspCoordinate_eq_and_ne_zero hu x i).1.ge (e.ge z.2)) (h3 i) v)⟩
open scoped Classical in
theorem eo_of_ln {p : ℕ} [Fact p.Prime] {S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q} {x u P} (h : IsTowerOverFourPuncturedLine S T x u P) : IsUnramifiedOutside₄ u ({0, 1, x} : Finset k) := by
  obtain ⟨-, -, hu, e, hP, hv⟩ := h
  have n0 (a : k) : u - algebraMap k _ a ≠ 0 := fun e => hu (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  refine (gaussPointInertiaCentralises_holds k Q T ⟨u, e ▸ mem_adjoin_simple_self k u⟩).1 _ ⟨fun a => hu (IntermediateField.isAlgebraic_iff.1 a), fun V a _ b z m => ?_⟩ fun O d a ha b m => by_contra fun d1 => ?_
  · obtain ⟨O, o⟩ := (level_places_extend_and_restrict T ⊤ isOpen_univ).1 V
    exact (valuation_map_le_iff_of_comap_eq _ o _ _).1 (valuation_le_uniformizer (n0 a) (z := z.1) ((adjoin_sub_algebraMap₂ u a).ge (e.ge z.2)) ((place_valuation_lt_one_iff_of_comap_eq₂ o _).2 b) ((place_valuation_lt_one_iff_of_comap_eq₂ o _).2 m))
  · obtain ⟨i, f, s⟩ := hP.2 O d d1 m
    have v := (valuation_lt_one_iff_of_movesPlace s _).2 (hv i)
    rw [tower_action_cuspCoordinate T hu e] at v
    change O.1.valuation (u - _) < 1 at b
    by_cases i2 : i = 2
    · subst i2
      refine ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ u⁻¹).1 v).elim (adjoin_cuspCoordinate_eq_and_ne_zero hu x 2).2 fun o => o ?_
      simpa using add_mem ((O.1.valuation_le_one_iff _).1 b.le) (O.2.1 a)
    · obtain ⟨t, m, e⟩ := cu_eq_sub_of_ne_two u x i i2
      have := O.1.valuation.map_sub_lt (e ▸ v) b
      rw [sub_sub_sub_cancel_left, ← map_sub, place_valuation_const_eq_one₃ O (sub_ne_zero.2 fun e => ha (by simpa [e] using m))] at this
      exact lt_irrefl _ this
omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem gn_iff_eq_genus {L : Type} [Field L] [Algebra k L] (af : Q →* RingAut L) (N : Subgroup Q) (F : CoordinatisedFunctionField k) (j : F.F →ₐ[k] L) (h : ∀ w, (∀ c ∈ N, af c w = w) ↔ ∃ f, j f = w) (n : ℕ) :
    IsFunctionFieldOfGenus k (fx k af N) n ↔ n = FunctionFieldAdelesRiemannRoch.gen k F.F := by
  have e' : {z | ∀ d ∈ N, af d z = z} = (j.fieldRange : Set L) := Set.ext fun w => (h w).trans AlgHom.mem_fieldRange.symm
  rw [fx, e', adjoin_self]
  exact (genusBasicProperties_holds k F.F j.fieldRange _ ⟨_, inferInstance, inferInstance, rfl⟩).1 (RingEquiv.refl _) (AlgEquiv.ofInjectiveField j).toRingEquiv
    (AlgEquiv.ofInjectiveField j).commutes _
open scoped Classical in
theorem towerReduces_of_coordinateRoots (km : CoordinateRootsInTower₂) (g0 : G0) : TowerReduces := by
  intro p _ k Q _ _ _ _ _ _ S T x u P hp hk hL k₀ _ _ _ O π hk₀ hπ hU
  obtain ⟨⟨R, hR⟩, gx⟩ := g0 p k Q S T x u P hp hk hL O hU
  obtain ⟨ζ, y, hζ, hy⟩ := km p k Q S T x u P hp hk hL 1
  have hE := eo_of_ln T hL
  obtain ⟨-, -, hu, hx, hP, -⟩ := hL
  have x01 : π x ≠ 0 ∧ π x ≠ 1 := by
    have a := (hπ.ne_zero_iff (mul_mem (mul_mem (natCast_mem O p) hU.2) (sub_mem (one_mem O) hU.2))).2 hU.1
    rw [hπ.mul _ (mul_mem (natCast_mem O p) hU.2) _ (sub_mem (one_mem O) hU.2), hπ.mul _ (natCast_mem O p) _ hU.2, hπ.sub (one_mem O) hU.2, hπ.one] at a
    exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul a), (sub_ne_zero.1 (right_ne_zero_of_mul a)).symm⟩
  have hB : ∀ b ∈ ({0, 1, x} : Finset k), b ∈ O := by simp [O.zero_mem, O.one_mem, hU.2]
  have hI : Set.InjOn π ({0, 1, x} : Finset k) := by
    intro a ha b hb e
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | rfl | simp [hπ.zero, hπ.one, x01.1, x01.2, x01.1.symm, x01.2.symm] at e
  have lev : ∀ N : OpenSubgroup Q, ∃ (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK) (F : CoordinatisedFunctionField k₀) (s : M.F → F.F) (U : ValuationSubring M.F), (∀ w, (∃ f, i f = w) ↔ ∀ c ∈ N, T.af c w = w) ∧
      i M.x = u ∧ (∀ R', LiesOverGaussPoint O u R' → ∀ z, (i : M.F →+* T.KK) z ∈ R' ↔ z ∈ U) ∧ NodalCurveReduction.IsResidueMap₂ U s ∧ (∀ a ∈ O, s (M.κ a) = F.κ (π a)) ∧ s M.x = F.x ∧
      FunctionFieldAdelesRiemannRoch.gen k₀ F.F = FunctionFieldAdelesRiemannRoch.gen k M.F ∧ F.deg = M.deg := fun N => by
    obtain ⟨M, i, hi, e⟩ := exists_functionField_fixed_by_openSubgroup T (x0 := ⟨u, hx.le (mem_adjoin_simple_self k u)⟩) hu N
    obtain rfl : i M.x = u := e
    obtain ⟨Φ⟩ := NodalCurveReduction.gaussFamilyFirstStatement_holds k k₀ O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
    obtain ⟨hs, hv⟩ := openImage_v_one_holds k k₀ O π hπ M _ Φ hB hI (MarkedSurfaceGroups.qh_et M i hE)
    have h1 : ∀ R', LiesOverGaussPoint O (i M.x) R' → ∃ v, Φ.R v = R'.comap i := fun R' h =>
      (Φ.all () (R'.comap i) ((ga_zero_one_iff_gs O M _).2 ((gs_map_iff (e := (i : M.F →+* T.KK)) (fun _ => Iff.rfl) i.commutes O M.x).1 h))).exists.imp fun _ h => h.2
    obtain ⟨v, -⟩ := h1 R hR
    refine ⟨M, i, Φ.F v, Φ.r v, Φ.R v, hi, rfl, fun R' h z => ?_, Φ.rs v, Φ.cs v, by simpa using Φ.tx v, (hv v).2.1, (hv v).1⟩
    obtain ⟨v', e⟩ := h1 R' h
    rw [Subsingleton.elim v v', e]; rfl
  have uq : ∀ R', LiesOverGaussPoint O u R' ↔ R' = R := fun R' => ⟨fun h => SetLike.ext fun z => by
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes T.lin.2 z
    obtain ⟨M, i, _, _, U, h1, -, h2, -⟩ := lev N.toOpenSubgroup
    obtain ⟨f, rfl⟩ := (h1 z).2 hN
    exact (h2 R' h f).trans (h2 R hR f).symm, fun e => e ▸ hR⟩
  have kp : ∀ d z, (T.af d : T.KK →+* T.KK) z ∈ R ↔ z ∈ R := fun d => (gx R d hR).1
  obtain ⟨L, _, r, hr⟩ : ∃ (L : Type) (_ : Field L) (r : T.KK → L), NodalCurveReduction.IsResidueMap₂ R r := ⟨_, _, _, NodalCurveReduction.isResidueMap_residue_valuationSubring R⟩
  obtain ⟨c, hc⟩ := exists_residueField_hom_of_mem_iff hπ hr hR.1
  let _ : Algebra k₀ L := c.toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k₀ L).injective
  choose ψ hψ using fun d => exists_residueField_hom_of_mem_iff hr hr (kp d)
  simp only [RingHom.coe_coe] at hψ kp
  have ψ1 : ∀ y, ψ 1 y = y := fun y => by
    obtain ⟨z, hz, rfl⟩ := hr.sur y
    rw [hψ _ _ hz, map_one]; rfl
  have ψm : ∀ d e y, ψ (d * e) y = ψ d (ψ e y) := fun d e y => by
    obtain ⟨z, hz, rfl⟩ := hr.sur y
    rw [hψ _ _ hz, hψ _ _ hz, hψ _ _ ((kp _ _).2 hz), map_mul]; rfl
  let af : Q →* RingAut L :=
    { toFun := fun d => RingEquiv.ofRingHom (ψ d) (ψ d⁻¹) (RingHom.ext fun y => by simp [← ψm, ψ1]) (RingHom.ext fun y => by simp [← ψm, ψ1])
      map_one' := RingEquiv.ext ψ1
      map_mul' := fun d e => RingEquiv.ext (ψm d e) }
  have ha : ∀ d, ∀ z ∈ R, af d (r z) = r (T.af d z) := hψ
  clear_value af
  have hc' : ∀ a ∈ O, r (algebraMap k _ a) = algebraMap k₀ L (π a) := fun a h => (hc a h).symm
  have hL : ProfiniteSurfaceGroupLocal.Lin k₀ af := by
    refine ⟨fun d a => ?_, fun y => ?_⟩
    · obtain ⟨a, h, rfl⟩ := hπ.sur a
      rw [← hc' a h, ha _ _ ((hR.1 a).2 h), T.lin.1]
    · obtain ⟨z, hz, rfl⟩ := hr.sur y
      simp only [ha _ z hz]
      exact ((isLocallyConstant_orbit_map₂ T.lin.2 z).comp r).isOpen_fiber _
  have hi : Function.Injective af := (injective_iff_map_eq_one af).2 fun d hd => (gx R d hR).2 fun z hz =>
    (hr.eq_iff ((kp _ _).2 hz) hz).1 (by rw [← ha d z hz, hd]; rfl)
  have uR : u ∈ R := (R.valuation_le_one_iff _).1 (by simpa using (hR.2 0 O.zero_mem).le)
  have lev0 : ∀ N : OpenSubgroup Q, ∃ (F : CoordinatisedFunctionField k₀) (j : F.F →ₐ[k₀] L), (∀ w, (∀ c ∈ N, af c w = w) ↔ ∃ f, j f = w) ∧ j F.x = r u ∧
      (∀ n, IsFunctionFieldOfGenus k (fx k T.af N) n → n = FunctionFieldAdelesRiemannRoch.gen k₀ F.F) ∧ (N = ⊤ → F.deg = 1) := fun N => by
    obtain ⟨M, i, F, s, U, h1, h2, h3, hs, h4, h5, h6, h8⟩ := lev N
    have h3 := h3 R hR
    obtain ⟨j, hj⟩ := exists_residueField_hom_of_mem_iff hs hr h3
    simp only [RingHom.coe_coe] at hj h3
    refine ⟨F, { j with commutes' := fun a => ?_ }, fun w => ⟨fun h => ?_, ?_⟩, ?_, fun n h => h6 ▸ (gn_iff_eq_genus T.af N M i (fun w => (h1 w).symm) n).1 h, fun e => ?_⟩
    · obtain ⟨a, h, rfl⟩ := hπ.sur a
      have h7 : i (M.κ a) ∈ R := by rw [i.commutes]; exact (hR.1 a).2 h
      refine (congrArg j (h4 a h).symm).trans ((hj _ ((h3 _).1 h7)).trans ?_)
      rw [i.commutes]; exact hc' a h
    · obtain ⟨z, hz, rfl⟩ := hr.sur w
      obtain ⟨w, hw, e, h7⟩ := exists_fixed_lift_of_fixed_residue T.lin.2 hr N.toSubgroup z fun d hd => ⟨(kp _ _).2 hz, by rw [← ha d z hz, h d hd]⟩
      obtain ⟨f, rfl⟩ := (h1 w).2 h7
      exact ⟨s f, (hj f ((h3 f).1 hw)).trans e⟩
    · rintro ⟨y, rfl⟩ d hd
      obtain ⟨f, hf, rfl⟩ := hs.sur y
      show af d (j (s f)) = j (s f)
      rw [hj f hf, ha _ _ ((h3 f).2 hf), (h1 _).1 ⟨f, rfl⟩ d hd]
    · show j F.x = r u
      rw [← h5, ← h2]
      exact hj _ ((h3 _).1 (h2 ▸ uR))
    · subst e
      rw [h8, deg_eq_one_iff_mem_adjoin M i, h2, hx]
      exact fun f => (tower_mem_fixedField_top_iff T _).2 fun d => (h1 _).1 ⟨f, rfl⟩ d trivial
  have gn : ∀ (N : OpenSubgroup Q) n, IsFunctionFieldOfGenus k (fx k T.af N) n → IsFunctionFieldOfGenus k₀ (fx k₀ af N) n := fun N n h => by
    obtain ⟨F, j, h1, -, h2, -⟩ := lev0 N
    exact (gn_iff_eq_genus af N F j h1 n).2 (h2 n h)
  obtain ⟨c1, c2⟩ := TowerLevels₃.curveTower_CM TowerLevels₃.fx_holds₂ TowerLevels₃.gs_holds₂ p k₀ Q hp hk₀ k L T af hL hi gn
  let T₀ : BranchedGaloisCover k₀ Q :=
    { KK := L, af := af, lin := hL, inj := hi, curveCondition := T.curveCondition.imp (gn ⊤), ram := T.ram.elim fun S₀ h => (c1 S₀ h).imp fun _ h => h.2 }
  obtain ⟨F, j, h1, h2, -, h3⟩ := lev0 ⊤
  have tr : Transcendental k₀ (r u) := fun h => by
    rw [← h2, isAlgebraic_algHom_iff j j.injective] at h
    exact (transcendental_algebraMap_iff (algebraMap (RatFunc k₀) F.F).injective).2 RatFunc.transcendental_X h
  have e0 : k₀⟮r u⟯ = fx k₀ T₀.af ⊤ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ((tower_mem_fixedField_iff T₀ ⊤ _).2 ((h1 _).2 ⟨_, h2⟩))) fun w hw => ?_
    obtain ⟨f, rfl⟩ := (h1 w).1 ((tower_mem_fixedField_iff T₀ ⊤ _).1 hw)
    exact h2 ▸ (deg_eq_one_iff_mem_adjoin F j).1 (h3 rfl) f
  have n0 : p ^ 1 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have ζO : ζ ∈ O := (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le n0).1 (by rw [← map_pow, hζ.pow_eq_one, map_one])).le
  have z1 : π ζ ≠ 1 := fun e => by
    have a := congrArg π (hζ.geom_sum_eq_zero (by simpa using (Fact.out : p.Prime).one_lt))
    rw [hπ.sum _ _ fun i _ => pow_mem ζO i, hπ.zero] at a
    simp [hπ.pow ζO, e, (Fact.out : p.Prime).ne_zero] at a
  have hy0 : ∀ i ≠ 2, r (y i) ^ p ^ 1 = cu (r u) (algebraMap k₀ L (π x)) i ∧ ∀ l ≠ 2, af (S.c l (ofAdd 1)) (r (y i)) = if l = i then π ζ • r (y i) else r (y i) := fun i i2 => by
    have a : cu u (algebraMap k _ x) i ∈ R ∧ r (cu u (algebraMap k _ x) i) = cu (r u) (algebraMap k₀ L (π x)) i := by
      fin_cases i
      · exact ⟨uR, rfl⟩
      · exact ⟨sub_mem uR R.one_mem, (hr.sub uR R.one_mem).trans (congrArg (r u - ·) hr.one)⟩
      · exact absurd rfl i2
      · exact ⟨sub_mem uR ((hR.1 x).2 hU.2), (hr.sub uR ((hR.1 x).2 hU.2)).trans (congrArg (r u - ·) (hc' x hU.2))⟩
    rw [← (hy i i2).1] at a
    have b : y i ∈ R := (R.valuation_le_one_iff _).1 ((pow_le_one_iff_of_nonneg zero_le n0).1 (map_pow R.valuation _ _ ▸ (R.valuation_le_one_iff _).2 a.1))
    refine ⟨(hr.pow b _).symm.trans a.2, fun l l2 => ?_⟩
    rw [ha _ _ b, (hy i i2).2 l l2]
    split_ifs
    · rw [Algebra.smul_def, Algebra.smul_def, hr.mul _ ((hR.1 ζ).2 ζO) _ b, hc' ζ ζO]
    · rfl
  obtain ⟨P₀, q1, q2⟩ := exists_pn_valuation_cu_lt_one T₀ T tr e0 (rootMarking_key T₀ (c := fun i => S.c i (ofAdd 1)) (by simpa [CuspidalExtension.rel, List.ofFn_succ, mul_assoc] using S.one) z1 n0 hy0) hP c2
  exact ⟨R, T₀, r, P₀, uq, hr, hc', ⟨x01.1, x01.2, tr, e0, q1, q2⟩, fun d z hz => (ha d z hz).symm⟩
end ProPGrothendieck.FourPuncturedLine.G

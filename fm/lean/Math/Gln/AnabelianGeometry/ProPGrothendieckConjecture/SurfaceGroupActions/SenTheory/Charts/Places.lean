import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.PlaceAvoidance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem isAlgebraic_adjoin_singleton_of_transcendental {r : X.Ω} (t : Transcendental (Qb p) r) (y : X.Ω) : IsAlgebraic (Algebra.adjoin (Qb p) {r}) y :=
  isAlgebraic_adjoin_iff.1 ((trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim _ (mem_adjoin_simple_self _ r) t).2.isAlgebraic y)
theorem transcendental_of_valuation_lt_one₂ {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {π : X.Ω} (b : π ≠ 0) (c : V.valuation π < 1) : Transcendental (Qb p) π := fun a => by
  obtain ⟨z, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 a
  exact b (by rw [(valuation_c_lt_one_iff v).1 c, map_zero])
theorem isRationalPlace_of_place {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : isRationalPlace (Qb p) V :=
  ⟨c_mem_valuationSubring v, fun _ m => ⟨_, valuation_sub_placeValue_lt_one v m⟩, fun _ b c => isAlgebraic_adjoin_singleton_of_transcendental (transcendental_of_valuation_lt_one₂ v b c)⟩
theorem valuation_comap_algebraMap_lt_one_iff {L : IntermediateField (Qb p) X.Ω} (V : X.ValuationRings) (f : L) : (V.comap (algebraMap L _)).valuation f < 1 ↔ V.valuation f < 1 := by
  simp [valuation_lt_one_iff_eq_zero_or_inv_notMem₃]
theorem eventually_cofinite_isUniformizerOn_sub_c (h : PlaceValuesAndConjugacy) (hp : p ≠ 2) {S : Set X.Ω} (fs : S.Finite) {D : Set (ValuationSubring (adjoin (Qb p) S))} (fd : D.Finite) {r : X.Ω} (m : r ∈ adjoin (Qb p) S)
    (t : Transcendental (Qb p) r) : ∀ᶠ z in cofinite, ∀ W ∈ X.PP r {z}, W.comap (algebraMap _ _) ∉ D ∧ isUniformizerOn (adjoin (Qb p) S) W (r - X.c z) := by
  have E := ((h p X hp).2 r t).2.2
  have l : ∀ z, ∀ W ∈ X.PP r {z}, W.valuation (r - X.c z) < 1 := fun z W w => (mem_and_ev_eq_iff_valuation_sub_c_lt_one w.1).1 w.2
  have n : ∀ z, r - X.c z ≠ 0 := fun z e => t (isAlgebraic_Qb_iff_mem_Cs.2 ⟨z, (sub_eq_zero.1 e).symm⟩)
  have mm := fun z => sub_mem m (IntermediateField.algebraMap_mem _ z)
  have A : ∀ d ∈ D, ∀ᶠ z in cofinite, ∀ W ∈ X.PP r {z}, W.comap (algebraMap _ _) ≠ d := fun d _ => Set.Subsingleton.finite fun z a z' b => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at a b
    obtain ⟨W, w, rfl⟩ := a
    obtain ⟨W', w', e⟩ := b
    have := (valuation_comap_algebraMap_lt_one_iff W' ⟨_, mm z'⟩).2 (l z' W' w')
    rw [e, valuation_comap_algebraMap_lt_one_iff] at this
    exact w.2.2.symm.trans (ev_eq_of_valuation_sub_c_lt_one w.1 this)
  have B : ∀ y ∈ S, ∀ᶠ z in cofinite, ∀ W ∈ X.PP r {z}, isLimitOfPolynomialsIn (Qb p) W (r - X.c z) y := fun y _ => by
    by_cases y0 : y = 0
    · exact .of_forall fun z W w => isLimitOfPolynomialsIn_of_mem_adjoin (isRationalPlace_of_place w.1) (n z) (l z W w) (y0 ▸ zero_mem _)
    obtain ⟨P, a, b⟩ := exists_aeval_eq_zero_and_aeval_derivative_ne_zero (isAlgebraic_adjoin_singleton_of_transcendental t y)
    filter_upwards [E y y0, E _ b] with z c d W w
    refine isLimitOfPolynomialsIn_of_simple_root_via_newton (isRationalPlace_of_place w.1) (n z) (l z W w) (Algebra.adjoin_le ?_) ((W.valuation_le_one_iff _).1 (c W w).le) P a (d W w)
    rw [Set.singleton_subset_iff]
    simpa [c_eq_algebraMap₂] using add_mem (Algebra.self_mem_adjoin_singleton (Qb p) (r - X.c z)) (Subalgebra.algebraMap_mem _ z)
  filter_upwards [(eventually_all_finite fd).2 A, (eventually_all_finite fs).2 B] with z a b W w
  exact ⟨fun o => a _ o W w rfl, isUniformizerOn_adjoin_of_isLimitOfPolynomialsIn (isRationalPlace_of_place w.1) (n z) (l z W w) (mm z) fun y o => b y o W w⟩
theorem pt_of_ev : PlaceValuesAndConjugacy → UnramifiedCoordinateExists := by
  intro h p _ X hp L D V fg nb fd v vd
  obtain ⟨x, x1, x2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 nb)
  have xt : Transcendental (Qb p) x := fun a => x2 (mem_bot.2 (isAlgebraic_Qb_iff_mem_Cs.1 a))
  obtain ⟨d1, d2⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim L x1 xt
  have F := (MarkedLine.rationalPointDecomposition_holds (Qb p) X.Ω L ∅ V ⟨fg, d1, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _, d2, Set.finite_empty⟩).2.2
  obtain ⟨S, rfl⟩ := fg
  obtain ⟨y, y1, y2, y3⟩ : ∃ y ∈ adjoin (Qb p) (S : Set X.Ω), y ≠ 0 ∧ V.valuation y < 1 := by
    by_cases m : x ∈ V
    · exact ⟨_, sub_mem x1 (IntermediateField.algebraMap_mem _ _), fun e => xt (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, (sub_eq_zero.1 e).symm⟩), valuation_sub_placeValue_lt_one v m⟩
    · exact ⟨_, inv_mem x1, inv_ne_zero fun e => m (e ▸ zero_mem _), Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr (by simpa using m))⟩
  obtain ⟨a, a1, a2, a3, a4⟩ := exists_isUniformizerOn_adjoin_of_finite (isRationalPlace_of_place v) y2 y3 S.finite_toSet y1
  obtain ⟨⟨u, u1⟩, u2, u3⟩ := exists_valuation_lt_one_avoiding_places (k := Qb p) (W := V.comap (algebraMap (adjoin (Qb p) (S : Set X.Ω)) _)) (c_mem_valuationSubring v)
    (Z := insert ⊤ {O | O ≠ V.comap (algebraMap _ _) ∧ ∃ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.valuation a < 1 ∧ W.comap (algebraMap _ _) = O})
    (((F ⟨a, a1⟩ fun e => a2 (congrArg Subtype.val e)).subset (by
      rintro _ ⟨-, W, w, l, rfl⟩
      exact ⟨c_mem_valuationSubring w, ((valuation_comap_algebraMap_lt_one_iff W ⟨a, a1⟩).2 l).ne⟩)).insert _) (by
      rintro _ (rfl | ⟨n, W, w, l, rfl⟩)
      · exact ⟨fun _ => trivial, ⟨a, a1⟩, (valuation_comap_algebraMap_lt_one_iff ..).2 a3, by simpa [valuation_lt_one_iff_eq_zero_or_inv_notMem₃, Subtype.ext_iff] using a2⟩
      · refine ⟨c_mem_valuationSubring w, by_contra fun o => n (comap_eq_comap_of_valuation_lt_one (isRationalPlace_of_place w) a1 a2 a3 fun f m b => by_contra fun c => o ⟨⟨f, m⟩, (valuation_comap_algebraMap_lt_one_iff ..).2 b, mt (valuation_comap_algebraMap_lt_one_iff ..).1 c⟩)⟩)
  replace u2 : V.valuation u < 1 := (valuation_comap_algebraMap_lt_one_iff ..).1 u2
  have u0 : u ≠ 0 := by simpa [valuation_lt_one_iff_eq_zero_or_inv_notMem₃, Subtype.ext_iff] using u3 ⊤ (.inl rfl)
  have q0 := pow_ne_zero 2 u0
  have lt : V.valuation (u ^ 2) < V.valuation a := by
    rw [sq, map_mul]; exact (mul_lt_of_lt_one_right ((Valuation.pos_iff _).2 u0) u2).trans_le (a4 u u1 u2)
  have rt : Transcendental (Qb p) (a / u ^ 2) := fun o => by
    have := (V.valuation_le_one_iff _).2 ((Pl_Qb_iff_Pl_padic.2 v).2 _ o)
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 q0)] at this
    exact this.not_gt lt
  obtain ⟨z, z1, z2⟩ := ((eventually_cofinite_isUniformizerOn_sub_c h hp S.finite_toSet fd (div_mem a1 (pow_mem u1 2)) rt).and (((h p X hp).2 _ rt).2.2 _ q0)).exists
  obtain ⟨t, ht⟩ : ∃ t, t = a - X.c z * u ^ 2 := ⟨_, rfl⟩
  have t1 : t ∈ adjoin (Qb p) (S : Set X.Ω) := ht ▸ sub_mem a1 (mul_mem (IntermediateField.algebraMap_mem _ z) (pow_mem u1 2))
  have sm : ∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → W.valuation (X.c z * u ^ 2) ≤ W.valuation (u ^ 2) := fun W w => by
    rw [map_mul]; exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (c_mem_valuationSubring w z))
  have tv : V.valuation t = V.valuation a := ht ▸ V.valuation.map_sub_eq_of_lt_left ((sm V v).trans_lt lt)
  have t0 : t ≠ 0 := fun e => a2 (by simpa [e] using tv.symm)
  have tt := transcendental_of_valuation_lt_one₂ v t0 (tv.trans_lt a3)
  have K : ∀ W ∈ X.PP t {0}, W.comap (algebraMap _ _) ∉ D ∧ isUniformizerOn (adjoin (Qb p) (S : Set X.Ω)) W (t - X.c 0) := fun W w => by
    have l : W.valuation t < 1 := (ev_eq_zero_iff_valuation_lt_one w.1 w.2.1).1 w.2.2
    have e : W.valuation t = W.valuation (u ^ 2) * W.valuation (a / u ^ 2 - X.c z) := by
      rw [← map_mul, ht]; congr 1; field_simp
    rw [map_zero, sub_zero]
    by_cases c : W.valuation (a / u ^ 2 - X.c z) < 1
    · have m : W ∈ X.PP (a / u ^ 2) {z} := ⟨w.1, (mem_and_ev_eq_iff_valuation_sub_c_lt_one w.1).2 c⟩
      rw [z2 W m, one_mul] at e
      exact ⟨(z1 W m).1, t1, t0, l, e ▸ (z1 W m).2.2.2.2⟩
    have b : W.valuation (u ^ 2) < 1 := ((le_mul_of_one_le_right' (not_lt.1 c)).trans_eq e.symm).trans_lt l
    have q : W.comap (algebraMap (adjoin (Qb p) (S : Set X.Ω)) _) = V.comap (algebraMap _ _) := by_contra fun o =>
      u3 _ (.inr ⟨o, W, w.1, by simpa [ht] using W.valuation.map_add_lt l ((sm W w.1).trans_lt b), rfl⟩)
        ((valuation_comap_algebraMap_lt_one_iff ..).2 (by rw [map_pow] at b; exact not_le.1 fun n => b.not_ge (one_le_pow₀ n)))
    refine ⟨q ▸ vd, t1, t0, l, fun f m n => ?_⟩
    have := (valuation_comap_algebraMap_lt_one_iff W ⟨f, m⟩).2 n
    rw [q, valuation_comap_algebraMap_lt_one_iff] at this
    have := (a4 f m this).trans_eq tv.symm
    rw [← div_le_one₀ ((Valuation.pos_iff _).2 t0), ← map_div₀, ValuationSubring.valuation_le_one_iff] at this ⊢
    exact (SetLike.ext_iff.1 q ⟨_, div_mem m t1⟩).2 this
  refine ⟨t, t1, _, tt, eventually_cofinite_isUniformizerOn_sub_c h hp S.finite_toSet fd t1 tt, ⟨v, (V.valuation_le_one_iff _).1 (tv.trans_lt a3).le, ?_⟩, fun W w => ?_⟩
  · rw [compl_compl, (ev_eq_zero_iff_valuation_lt_one v ((V.valuation_le_one_iff _).1 (tv.trans_lt a3).le)).2 (tv.trans_lt a3)]; exact K
  obtain ⟨w1, w2, w3⟩ := w
  rw [compl_compl] at w3
  obtain ⟨b, c⟩ := w3 W ⟨w1, w2, rfl⟩
  refine ⟨b, fun s m e => mem_Fx_iff_forall_apply_eq.2 ?_⟩
  obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 m
  exact ringHom_fixes_of_fixes_uniformizer (isRationalPlace_of_place w1) c (s : X.Ω →+* X.Ω) s2 (by simp [s1, s2]) fun x o => (smul_valuationSubring_eq_iff₂.1 e x).2 o
end ProPGrothendieck.SenTheoryCharts

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.LocalCoordinate
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem derivation_eval_polynomial {k F : Type} [Field k] [Field F] [Algebra k F] (θ : Derivation k F F) (t : F) (G : F[X]) : θ (G.eval t) = G.derivative.eval t * θ t + G.sum fun i a => θ a * t ^ i := by
  induction G using Polynomial.induction_on' with
  | add p q a b => rw [eval_add, map_add, a, b, sum_add_index _ _ _ (by simp) (by simp [add_mul]), map_add, eval_add]; ring
  | monomial n a => rw [sum_monomial_index _ _ (by simp)]; simp [derivative_monomial, θ.leibniz_pow]; ring
theorem exists_approx_removing_simple_poles {F : Type} [Field F] [Algebra (Qb p) F] {u : F} {L : IntermediateField (Qb p) F} (uL : u ∈ L) (ut : Transcendental (Qb p) u) {δ : (Qb p)[X]} {B ε : ℝ} (B0 : 0 ≤ B) (ε0 : 0 ≤ ε)
    (ur : ∀ V c, IsPlaceTrivialOnConstants (Qb p) V → hasValueAt₃ V u c → δ.eval c ≠ 0 → ∀ a, V.valuation a < 1 → V.valuation a ≤ V.valuation (u - algebraMap _ F c))
    (sp : ∀ V₀ c, IsPlaceTrivialOnConstants (Qb p) V₀ → ‖c‖ ≤ 1 → hasValueAt₃ V₀ u c → δ.eval c ≠ 0 → ∃ h ∈ L, (∀ V, IsPlaceTrivialOnConstants (Qb p) V → u ∈ V → h ∈ V) ∧ rgB p u h B ∧ V₀.valuation (h - aeval u δ) < 1 ∧
      ∀ V, IsPlaceTrivialOnConstants (Qb p) V → hasValueAt₃ V u c → V.valuation h < 1 ∨ (V : Set F) ∩ L = ↑V₀ ∩ ↑L) {T : Set (Set F)} (f : T.Finite) : ∀ g ∈ L, (∀ V c, IsPlaceTrivialOnConstants (Qb p) V → ‖c‖ ≤ 1 → hasValueAt₃ V u c → aeval u δ ^ 2 * g ∈ V ∨
      ↑V ∩ ↑L ∈ T ∧ δ.eval c ≠ 0 ∧ ∃ ρ : Qb p, ‖ρ‖ ≤ ε ∧ aeval u δ ^ 2 * (g - algebraMap _ F ρ / (u - algebraMap _ F c)) ∈ V) →
    ∃ φ ∈ L, HasNoPoleOverDisc p u (aeval u δ ^ 2 * φ) ∧ ∀ w r, LiesOverDiscRadiusGe p w u r → w (g - φ) * (‖δ.leadingCoeff‖ * r ^ δ.natDegree * r) ≤ B * ε := by
  induction T, f using Set.Finite.induction_on with
  | empty => exact fun g m h => ⟨g, m, fun V c a b e => by simpa using h V c a b e, fun w r _ => by simpa using mul_nonneg B0 ε0⟩
  | @insert t T _ _ i =>
    intro g m h
    by_cases x : ∃ V c, IsPlaceTrivialOnConstants (Qb p) V ∧ ‖c‖ ≤ 1 ∧ hasValueAt₃ V u c ∧ ↑V ∩ ↑L = t ∧ δ.eval c ≠ 0 ∧ ∃ ρ : Qb p, ‖ρ‖ ≤ ε ∧ aeval u δ ^ 2 * (g - algebraMap _ F ρ / (u - algebraMap _ F c)) ∈ V
    swap
    · exact i g m fun V c a b e => (h V c a b e).imp_right fun o => ⟨o.1.resolve_left fun y => x ⟨V, c, a, b, e, y, o.2⟩, o.2⟩
    obtain ⟨V₀, c, a₀, b₀, e₀, rfl, n, ρ, r1, r2⟩ := x
    obtain ⟨H, HL, HV, HB, H1, H2⟩ := sp V₀ c a₀ b₀ e₀ n
    have t0 : u - algebraMap _ F c ≠ 0 := fun e => ut (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap c)
    have d0 : aeval u δ ≠ 0 := fun e => ut ⟨δ, by rintro rfl; simp at n, e⟩
    have gL : g - algebraMap _ F ρ * H / (aeval u δ * (u - algebraMap _ F c)) ∈ L := sub_mem m (div_mem (mul_mem (L.algebraMap_mem _) HL) (mul_mem (aeval_mem_intermediateField uL δ) (sub_mem uL (L.algebraMap_mem _))))
    obtain ⟨φ, φL, φ1, φ2⟩ := i _ gL fun V c' a b e => by
      have k : ∀ {V y}, IsPlaceTrivialOnConstants (Qb p) V → u ∈ V → y / (u - algebraMap _ F c) ∈ V → aeval u δ ^ 2 * (algebraMap _ F ρ * y / (aeval u δ * (u - algebraMap _ F c))) ∈ V := fun a b e => by
        convert mul_mem (mul_mem (place_aeval_mem a b δ) (place_algebraMap_mem a ρ)) e using 1
        field_simp
      by_cases s : (V : Set F) ∩ L = ↑V₀ ∩ ↑L
      · refine .inl (s.ge ⟨SetLike.mem_coe.2 ?_, mul_mem (pow_mem (aeval_mem_intermediateField uL δ) 2) gL⟩).1
        convert sub_mem r2 (k a₀ (mem_place_of_valuation_sub_lt_one₃ a₀ e₀) (div_mem_of_valuation_le₃ (ur _ _ a₀ e₀ n _ H1))) using 1
        field_simp; ring
      have z := k (y := H) a (mem_place_of_valuation_sub_lt_one₃ a e) (by
        obtain rfl | o := eq_or_ne c' c
        · exact div_mem_of_valuation_le₃ (ur _ _ a e n _ ((H2 V a e).resolve_right s))
        · exact div_mem_of_valuation_eq_one (HV V a (mem_place_of_valuation_sub_lt_one₃ a e)) (valuation_eq_one_of_hasValueAt a (by simpa [hasValueAt₃] using e) (sub_ne_zero.2 o)))
      refine (h V c' a b e).imp (fun y => mul_sub (aeval u δ ^ 2) _ _ ▸ sub_mem y z) fun ⟨y1, y2, ρ', y3, y⟩ => ⟨y1.resolve_left s, y2, ρ', y3, ?_⟩
      rw [sub_right_comm, mul_sub]; exact sub_mem y z
    refine ⟨φ, φL, φ1, fun w r I => ?_⟩
    have r0 := I.2.2.1
    rw [← sub_add_cancel (g - φ) (algebraMap _ F ρ * H / (aeval u δ * (u - algebraMap _ F c))), sub_right_comm]
    refine (mul_le_mul_of_nonneg_right (I.1.1 _ _) (by positivity)).trans ?_
    rw [max_mul_of_nonneg _ _ (by positivity)]
    refine max_le (φ2 w r I) ((mul_le_mul_of_nonneg_left (mul_le_mul (norm_leadingCoeff_mul_pow_le_abs_aeval I δ) (I.2.2.2 c) r0.le (w.nonneg _)) (w.nonneg _)).trans ?_)
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ (mul_ne_zero d0 t0), map_mul, I.1.2, mul_comm]
    exact mul_le_mul (HB w I.1 I.2.1) r1 (norm_nonneg _) B0
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (T : BranchedGaloisCover (Qb p) Q) {O O' : OpenSubgroup Q} {u a : T.KK} {V V₀ : ValuationSubring T.KK} {d : Q}
omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_conj_place_of_eq_on_fx (h : IsPlaceTrivialOnConstants (Qb p) V) (h₀ : IsPlaceTrivialOnConstants (Qb p) V₀) (s : ∀ a ∈ fx (Qb p) T.af O, a ∈ V ↔ a ∈ V₀) : ∃ d ∈ O, ∀ z, z ∈ V ↔ T.af d z ∈ V₀ := by
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨d, e⟩ := ((AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (Qb p) _ O.toSubgroup T.KK (T.af.comp O.toSubgroup.subtype) _ ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩ (level_is_fixed_field_of_subgroup T O)).2.2
    ⟨V, place_algebraMap_mem h, h.1⟩ ⟨V₀, place_algebraMap_mem h₀, h₀.1⟩).1 (SetLike.ext fun z : fx (Qb p) T.af O => s z z.2)
  exact ⟨d, d.2, e⟩
omit [TotallyDisconnectedSpace Q] in
theorem finiteDimensional_adjoin_fixedField (uL : u ∈ fx (Qb p) T.af O) (ut : Transcendental (Qb p) u) : FiniteDimensional (Qb p)⟮(⟨u, uL⟩ : fx (Qb p) T.af O)⟯ (fx (Qb p) T.af O) :=
  let ⟨_, h⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 O O.isOpen).1; CurveTowers.S.finiteDimensional_adjoin_transcendental_of_genus h fun o => ut (o.algHom (fx (Qb p) T.af O).val)
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem fixedField_le_of_le (l : O' ≤ O) : fx (Qb p) T.af O ≤ fx (Qb p) T.af O' := fun z m => (tower_mem_fixedField_iff T _ z).2 fun d n => (tower_mem_fixedField_iff T _ z).1 m d (l n)
omit [T2Space Q] in
theorem exists_le_mem_fixedField (O : OpenSubgroup Q) (a : T.KK) : ∃ O' ≤ O, a ∈ fx (Qb p) T.af O' :=
  let ⟨N, h⟩ := exists_openNormalSubgroup_fixes T.lin.2 a; ⟨O ⊓ N.toOpenSubgroup, inf_le_left, (tower_mem_fixedField_iff T _ a).2 fun d n => h d n.2⟩
variable [Algebra (Qb p)[X] T.KK] (hu : ∀ q, algebraMap (Qb p)[X] T.KK q = aeval u q) (uL : u ∈ fx (Qb p) T.af O)
include hu uL
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem isIntegral_af_of_isIntegral (m : d ∈ O) (i : IsIntegral (Qb p)[X] a) : IsIntegral (Qb p)[X] (T.af d a) :=
  i.map_of_comp_eq (RingHom.id _) (T.af d : T.KK →+* T.KK) (RingHom.ext fun q => ((tower_mem_fixedField_iff T _ _).1 (hu q ▸ aeval_mem_intermediateField uL q) d m).symm)
variable (ut : Transcendental (Qb p) u) [Algebra.IsAlgebraic (Qb p)[X] T.KK] {g : ℕ} (fu : T.IsFreeOnPlacesWithGenus g) (l : O' ≤ O)
include ut fu l
omit [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_integral_separating_conj_places (m : d ∈ O) (n : d ∉ O') : ∃ B, 0 ≤ B ∧ ∀ V₀ (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V₀ → hasValueAt₃ V₀ u c → ∃ h ∈ fx (Qb p) T.af O', IsIntegral (Qb p)[X] h ∧ V₀.valuation (h - 1) < 1 ∧ V₀.valuation (T.af d h) < 1 ∧ (‖c‖ ≤ 1 → rgB p u h B) := by
  by_cases x : ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ u ∈ V
  swap
  · exact ⟨0, le_rfl, fun V c h E => (x ⟨V, h, mem_place_of_valuation_sub_lt_one₃ h E⟩).elim⟩
  let A := (integralClosure (Qb p)[X] T.KK).toSubring
  have top : Ideal.span {x : A | ∃ b ∈ fx (Qb p) T.af O', IsIntegral (Qb p)[X] b ∧ x = b - T.af d b} = ⊤ := by
    by_contra o
    obtain ⟨W, h, uW, s⟩ : ∃ W, IsPlaceTrivialOnConstants (Qb p) W ∧ u ∈ W ∧ ∀ b ∈ fx (Qb p) T.af O', IsIntegral (Qb p)[X] b → W.valuation (b - T.af d b) < 1 := by
      obtain ⟨W, w1, w2⟩ := Ideal.image_subset_nonunits_valuationSubring _ o
      have w3 := fun b r i => w2 ⟨⟨_, IsIntegral.sub i (isIntegral_af_of_isIntegral T hu uL m i)⟩, Ideal.subset_span ⟨b, r, i, rfl⟩, rfl⟩
      by_cases t : W = ⊤
      · obtain ⟨V, h, uV⟩ := x
        refine ⟨V, h, uV, fun b r i => ?_⟩
        rw [show b - T.af d b = 0 from (W.mem_nonunits_iff_or.1 (w3 b r i)).resolve_right fun o => o (t.ge trivial)]
        simp
      exact ⟨W, place_of_ne_top_of_isAlgClosed t fun c => w1 (isIntegral_polynomial_algebraMap_const hu c), by simpa [hu] using w1 (isIntegral_algebraMap (x := X)), fun b r i => W.mem_nonunits_iff.1 (w3 b r i)⟩
    obtain ⟨c, E⟩ := exists_hasValueAt_of_mem hu ut h uW
    have lt := valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) (V := W) (U := W.comap (T.af d : T.KK →+* T.KK)) fun _ => .rfl
    have h' : IsPlaceTrivialOnConstants (Qb p) (W.comap (T.af d : T.KK →+* T.KK)) := place_of_ne_top_of_isAlgClosed (fun o => h.1 (top_unique fun a _ => by simpa using o.ge (show (T.af d).symm a ∈ _ from trivial)))
      fun c => show T.af d _ ∈ W from (T.lin.1 d c).symm ▸ place_algebraMap_mem h c
    have E' : hasValueAt₃ (W.comap (T.af d : T.KK →+* T.KK)) u c := (lt _).1 (by rwa [RingHom.coe_coe, (tower_mem_fixedField_iff T _ _).1 (sub_mem uL (IntermediateField.algebraMap_mem _ c)) d m])
    obtain ⟨d', m', e⟩ := exists_conj_place_of_eq_on_fx T (O := O') h h' fun a r => ⟨mem_of_mem_of_integral_valuation_lt_one hu ut h' h (mem_place_of_valuation_sub_lt_one₃ h' E') E (fixedField_le_of_le T l uL) (fun b r i o => by simpa using W.valuation.map_add_lt (s b r i) ((lt _).2 o)) r,
      mem_of_mem_of_integral_valuation_lt_one hu ut h h' uW E' (fixedField_le_of_le T l uL) (fun b r i o => (lt _).1 (by simpa using W.valuation.map_sub_lt o (s b r i))) r⟩
    exact n (eq_inv_of_mul_eq_one_left (fu.2 ⟨W, place_algebraMap_mem h, h.1⟩ (d * d') fun z => by rw [map_mul]; exact e z) ▸ inv_mem m')
  have := top.ge (Submodule.mem_top (x := 1))
  rw [show (1 : T.KK) = (1 : A) from rfl]
  generalize (1 : A) = y at this
  induction this using Submodule.span_induction with
  | mem y s =>
    obtain ⟨b, r, i, e⟩ := s
    obtain ⟨B, b1, b2, -⟩ := exists_norm_value_le_of_isIntegral hu i
    obtain ⟨D, d1, -, d2⟩ := exists_norm_value_le_of_isIntegral hu (isIntegral_af_of_isIntegral T hu uL m i)
    refine ⟨B + D, by linarith, fun V c h E => ?_⟩
    obtain ⟨a, s⟩ := exists_hasValueAt_of_mem hu ut h (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) (isIntegral_af_of_isIntegral T hu uL m i))
    exact ⟨_, sub_mem r (IntermediateField.algebraMap_mem _ a), i.sub (isIntegral_polynomial_algebraMap_const hu a), by rwa [e, sub_sub_sub_cancel_left], by rwa [map_sub, T.lin.1],
      fun o w j k => (w.sub_le_add _ _).trans (add_le_add (b2 w j k) ((j.2 a).trans_le (d2 V c a h o E s)))⟩
  | zero => exact ⟨0, le_rfl, fun V c h E => ⟨0, zero_mem _, isIntegral_zero, by simp, by simp, fun _ w _ _ => by simp⟩⟩
  | add y z _ _ i j =>
    obtain ⟨B, b0, i⟩ := i; obtain ⟨D, d0, j⟩ := j
    refine ⟨B + D, by positivity, fun V c h E => ?_⟩
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := i V c h E; obtain ⟨b, b1, b2, b3, b4, b5⟩ := j V c h E
    exact ⟨a + b, add_mem a1 b1, a2.add b2, by rw [Subring.coe_add, add_sub_add_comm]; exact V.valuation.map_add_lt a3 b3, by rw [map_add]; exact V.valuation.map_add_lt a4 b4,
      fun o w j k => (w.add_le _ _).trans (add_le_add (a5 o w j k) (b5 o w j k))⟩
  | smul y z _ i =>
    obtain ⟨B, b0, i⟩ := i
    obtain ⟨D, d1, -, d2⟩ := exists_norm_value_le_of_isIntegral hu y.2
    refine ⟨D * B, by positivity, fun V c h E => ?_⟩
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := i V c h E
    obtain ⟨e, s⟩ := exists_hasValueAt_of_mem hu ut h (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) y.2)
    refine ⟨_, mul_mem (IntermediateField.algebraMap_mem _ e) a1, (isIntegral_polynomial_algebraMap_const hu e).mul a2, ?_, by rw [map_mul, T.lin.1]; exact valuation_mul_lt_one_of_mem₄ (place_algebraMap_mem h e) a4,
      fun o w j k => by rw [map_mul, j.2]; exact mul_le_mul (d2 V c e h o E s) (a5 o w j k) (w.nonneg _) (by linarith)⟩
    convert V.valuation.map_sub_lt (valuation_mul_lt_one_of_mem₄ (place_algebraMap_mem h e) a3) (valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) z.2) s) using 2
    rw [smul_eq_mul, Subring.coe_mul]; ring
theorem exists_integral_separating_conjugate_places : ∃ B, 0 ≤ B ∧ ∀ V₀ (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V₀ → hasValueAt₃ V₀ u c → ∃ h ∈ fx (Qb p) T.af O', IsIntegral (Qb p)[X] h ∧ hasValueAt₃ V₀ h (1 : Qb p) ∧ (∀ d ∈ O, d ∉ O' → V₀.valuation (T.af d h) < 1) ∧ (‖c‖ ≤ 1 → rgB p u h B) := by
  suffices ∀ S : Set (Q ⧸ O'.toSubgroup), S.Finite → ∃ B, 0 ≤ B ∧ ∀ V₀ (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V₀ → hasValueAt₃ V₀ u c → ∃ h ∈ fx (Qb p) T.af O', IsIntegral (Qb p)[X] h ∧ hasValueAt₃ V₀ h (1 : Qb p) ∧
    (∀ d ∈ O, d ∉ O' → ↑d ∈ S → V₀.valuation (T.af d h) < 1) ∧ (‖c‖ ≤ 1 → rgB p u h B) by simpa using this _ Set.finite_univ
  intro S f
  induction S, f using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_le_one, fun V c h E => ⟨1, one_mem _, isIntegral_one, by simp [hasValueAt₃], by simp, fun _ w _ _ => by simp⟩⟩
  | @insert x S _ _ i =>
    obtain ⟨B, b0, i⟩ := i
    by_cases s : ∃ d ∈ O, d ∉ O' ∧ ↑d = x
    swap
    · exact ⟨B, b0, fun V c h E => (i V c h E).imp fun a ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, a2, a3, fun d m n o => a4 d m n (o.resolve_left fun e => s ⟨d, m, n, e⟩), a5⟩⟩
    obtain ⟨d, m, n, rfl⟩ := s
    obtain ⟨D, d0, j⟩ := exists_integral_separating_conj_places T hu uL ut fu l m n
    refine ⟨B * D, by positivity, fun V c h E => ?_⟩
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := i V c h E; obtain ⟨b, b1, b2, b3, b4, b5⟩ := j V c h E
    refine ⟨a * b, mul_mem a1 b1, a2.mul b2, by simpa using place_valuation_mul_sub_lt_one h a3 (d := 1) (by simpa using b3), fun e m' n' o => ?_, fun o w j k => by rw [map_mul]; exact mul_le_mul (a5 o w j k) (b5 o w j k) (w.nonneg _) b0⟩
    rw [map_mul]
    rcases o with o | o
    · refine valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) (isIntegral_af_of_isIntegral T hu uL m' a2)) ?_
      rwa [← (tower_mem_fixedField_iff T _ b).1 b1 _ (QuotientGroup.eq.1 o), ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
    · rw [mul_comm]; exact valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu h (mem_place_of_valuation_sub_lt_one₃ h E) (isIntegral_af_of_isIntegral T hu uL m' b2)) (a4 e m' n' o)
omit l in
theorem mul_derivation_mem_place [TotallyDisconnectedSpace Q] (θ : Derivation (Qb p) T.KK T.KK) {δ : T.KK} (hδ : ∀ a ∈ fx (Qb p) T.af O, IsIntegral (Qb p)[X] a → IsIntegral (Qb p)[X] (δ * θ a)) (h : IsPlaceTrivialOnConstants (Qb p) V) (uV : u ∈ V) (m : a ∈ V) : δ * θ a ∈ V := by
  classical
  obtain ⟨c, E⟩ := exists_hasValueAt_of_mem hu ut h uV
  obtain ⟨O', l, aL⟩ := exists_le_mem_fixedField T O a
  have dv : ∀ {s t : T.KK}, s ∈ V → V.valuation t = 1 → δ * θ (t * s) ∈ V → δ * θ t ∈ V → δ * θ s ∈ V := fun {s t} m o x y => by
    have t0 : t ≠ 0 := by rintro rfl; simp at o
    convert div_mem_of_valuation_eq_one (sub_mem x (mul_mem m y)) o using 1
    rw [θ.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have gd : ∀ t ∈ fx (Qb p) T.af O', IsIntegral (Qb p)[X] t → V.valuation t = 1 → (∀ d ∈ O, d ∉ O' → V.valuation (T.af d t) < 1) → δ * θ t ∈ V := fun t tL i o s => by
    have f : ((fun d => T.af d t) '' O).Finite := (isLocallyConstant_orbit_map₂ T.lin.2 t).range_finite.subset (Set.image_subset_range _ _)
    have tS : t ∈ f.toFinset := f.mem_toFinset.2 ⟨1, O.one_mem, by simp⟩
    have cf : ∀ j, δ * θ ((∏ s ∈ f.toFinset, (X - C s)).coeff j) ∈ V := fun j => mem_valuationSubring_of_isIntegral₁₄ hu h uV (hδ _ ((tower_mem_fixedField_iff T _ _).2 fun d n => by
      rw [← RingHom.coe_coe, ← coeff_map, Polynomial.map_prod]
      congr 2
      refine Finset.prod_equiv (T.af d).toEquiv (fun w => ?_) fun _ _ => by simp
                                                                            all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | (ext; rfl) | (congr 1; done) | (congr; done))
      simp only [Set.Finite.mem_toFinset]
      exact ⟨by rintro ⟨e, r, rfl⟩; exact ⟨d * e, O.mul_mem n r, by simp⟩, fun ⟨e, r, x⟩ => ⟨d⁻¹ * e, O.mul_mem (O.inv_mem n) r, (T.af d).injective (by rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]; exact x)⟩⟩)
      (isIntegral_coeff_prod _ _ (fun s r j => by
        obtain ⟨e, r', rfl⟩ := f.mem_toFinset.1 r
        simp [coeff_X, coeff_C, IsIntegral.sub, apply_ite (IsIntegral (Qb p)[X]), isIntegral_one, isIntegral_zero, isIntegral_af_of_isIntegral T hu uL r' i]) j))
    have e := derivation_eval_polynomial θ t (∏ s ∈ f.toFinset, (X - C s))
    have x : δ * (∏ s ∈ f.toFinset, (X - C s)).sum (fun i a => θ a * t ^ i) ∈ V := by
      rw [Polynomial.sum, Finset.mul_sum]
      exact sum_mem fun j _ => mul_assoc δ _ _ ▸ mul_mem (cf j) (pow_mem (mem_valuationSubring_of_isIntegral₁₄ hu h uV i) j)
    generalize (∏ s ∈ f.toFinset, (X - C s)).sum (fun i a => θ a * t ^ i) = y at e x
    have un : V.valuation (∏ s ∈ f.toFinset.erase t, (t - s)) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun s r => ?_
      obtain ⟨d, n, rfl⟩ := f.mem_toFinset.1 (Finset.mem_of_mem_erase r)
      exact (V.valuation.map_sub_eq_of_lt_left (o ▸ s d n fun q => Finset.ne_of_mem_erase r ((tower_mem_fixedField_iff T _ t).1 tL d q))).trans o
    rw [← Finset.mul_prod_erase _ _ tS] at e
    simp only [eval_mul, derivative_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, map_zero, eval_add, add_zero, derivative_X_sub_C, one_mul, eval_prod] at e
    convert div_mem_of_valuation_eq_one (neg_mem x) un using 1
    rw [eq_div_iff fun q => by simp [q] at un]
    linear_combination -δ * e
  obtain ⟨_, -, sg⟩ := exists_integral_separating_conjugate_places T hu uL ut fu l
  obtain ⟨b, b1, b2, b3, b4, -⟩ := sg V c h E
  have b5 := valuation_eq_one_of_hasValueAt h b3 one_ne_zero
  have g1 : ∀ s ∈ fx (Qb p) T.af O', IsIntegral (Qb p)[X] s → V.valuation s = 1 → δ * θ s ∈ V := fun s r i o => dv (mem_valuationSubring_of_isIntegral₁₄ hu h uV i) b5
    (gd _ (mul_mem b1 r) (b2.mul i) (by simp [b5, o]) fun d m n => by rw [mul_comm, map_mul]; exact valuation_mul_lt_one_of_mem₄ (mem_valuationSubring_of_isIntegral₁₄ hu h uV (isIntegral_af_of_isIntegral T hu uL m i)) (b4 d m n)) (gd b b1 b2 b5 b4)
  obtain ⟨t, tL, i, j, o⟩ := exists_integral_unit_denominator₃ hu ut h E (fixedField_le_of_le T l uL) aL m
  refine dv m o ?_ (g1 t tL i o)
  rcases ((V.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral₁₄ hu h uV j)).eq_or_lt with q | q
  · exact g1 _ (mul_mem tL aL) j q
  · have := g1 _ (add_mem (one_mem _) (mul_mem tL aL)) (isIntegral_one.add j) (V.valuation.map_one_add_of_lt q)
    rwa [map_add, θ.map_one_eq_zero, zero_add] at this
end ProPGrothendieck.MotivicMarkedExtensions.T1.H

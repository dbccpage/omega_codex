import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.V Finset Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {V : ValuationSubring Ω} {a : Ω}
theorem isAlgebraic_iff_exists_eq_algebraMap [IsAlgClosed K] : IsAlgebraic K a ↔ ∃ c, a = algebraMap K Ω c :=
  ⟨fun h => (minpoly.mem_range_of_degree_eq_one K a (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))).imp fun _ => Eq.symm, by rintro ⟨c, rfl⟩; exact isAlgebraic_algebraMap c⟩
theorem exists_eq_algebraMap_of_mem_places [IsAlgClosed K] (h : ∀ V, IsPlaceTrivialOnConstants K V → a ∈ V) : ∃ c, a = algebraMap K Ω c := by
  by_contra n
  have : IsIntegrallyClosedIn (integralClosure K Ω).toSubring Ω := inferInstanceAs (IsIntegrallyClosedIn (integralClosure K Ω) Ω)
  obtain ⟨V, l, m⟩ := (integralClosure K Ω).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := a) fun i => n (isAlgebraic_iff_exists_eq_algebraMap.1 (IsIntegral.isAlgebraic i))
  exact m (h V ⟨by rintro rfl; exact m trivial, fun x i => l i.isIntegral⟩)
theorem isPlace_comap_ringEquiv [IsAlgClosed K] (σ : Ω ≃+* Ω) (h : ∀ c, ∃ c', σ (algebraMap K Ω c) = algebraMap K Ω c') (v : IsPlaceTrivialOnConstants K V) : IsPlaceTrivialOnConstants K (V.comap σ.toRingHom) := by
  refine ⟨fun e => v.1 (eq_top_iff.2 (σ.surjective.forall.2 fun x _ => (e.ge trivial : x ∈ V.comap σ.toRingHom))), fun x i => ?_⟩
  obtain ⟨c, rfl⟩ := isAlgebraic_iff_exists_eq_algebraMap.1 i
  exact v.2 _ (isAlgebraic_iff_exists_eq_algebraMap.2 (h c))
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₈ : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem place_constant_unique (v : IsPlaceTrivialOnConstants K V) {c c' : K} (h : V.valuation (a - algebraMap K Ω c) < 1) (h' : V.valuation (a - algebraMap K Ω c') < 1) : c = c' := by
  have := valuation_lt_one_iff_eq_zero_or_inv_notMem₈.1 (V.valuation.map_sub_lt h' h)
  rw [sub_sub_sub_cancel_left, ← map_sub, ← map_inv₀, map_eq_zero, sub_eq_zero] at this
  exact this.resolve_right fun n => n (v.2 _ (isAlgebraic_algebraMap _))
theorem mem_place_of_valuation_sub_lt_one (v : IsPlaceTrivialOnConstants K V) {c : K} (h : V.valuation (a - algebraMap K Ω c) < 1) : a ∈ V := by
  simpa using add_mem ((V.valuation_le_one_iff _).1 h.le) (v.2 _ (isAlgebraic_algebraMap c))
theorem eq_zero_of_add_algebraMap_sq_eq_aeval [CharZero K] {x y : Ω} {f : Cubic K} {c : K} (G : K[X]) (t : Transcendental K x) (o : LiesOnCubicCurve (f.map (algebraMap K Ω)) x y) (h : (y + algebraMap K Ω c) ^ 2 = aeval x G) : c = 0 := by
  by_contra n
  obtain ⟨a1, -, e⟩ := o
  rw [Cubic.map_toPoly, eval_map_algebraMap] at e
  have a0 : f.a ≠ 0 := fun z => by simp [Cubic.map, z] at a1
  have := transcendental_iff_injective.1 t (a₁ := C (4 * c ^ 2) * f.toPoly) (a₂ := (G - f.toPoly - C (c ^ 2)) ^ 2) (by
    simp only [map_mul, map_pow, map_sub, aeval_C, ← e, ← h, map_ofNat]
    ring)
  have := congrArg natDegree this
  rw [natDegree_C_mul (by simpa using n), natDegree_pow, Cubic.natDegree_of_a_ne_zero a0] at this
  omega
end
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {U : Subgroup Y.Q} {V V' : ValuationSubring T.KK} {a : T.KK}
theorem mem_fixed_iff_forall_action_eq : a ∈ fx (Qb p) T.af U ↔ ∀ d ∈ U, T.af d a = a := by
  refine ⟨fun h d m => ?_, fun h => subset_adjoin _ _ h⟩
  induction h using adjoin_induction with
  | mem x h => exact h d m
  | algebraMap c => exact T.lin.1 d c
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem mem_translate_iff_action_inv_mem (d : Y.Q) : a ∈ mv T d V ↔ T.af d⁻¹ a ∈ V := by rw [map_inv]; rfl
theorem isPlace_translate_by (d : Y.Q) (v : IsPlaceTrivialOnConstants (Qb p) V) : IsPlaceTrivialOnConstants (Qb p) (mv T d V) := isPlace_comap_ringEquiv _ (fun c => ⟨c, (RingEquiv.symm_apply_eq _).2 (T.lin.1 d c).symm⟩) v
theorem mem_iff_mem_of_conjugate_of_fixed (h : PlaceRelationOverLayer T U V V') (m : a ∈ fx (Qb p) T.af U) : a ∈ V' ↔ a ∈ V := by
  obtain ⟨d, o, rfl⟩ := h
  rw [mem_translate_iff_action_inv_mem, mem_fixed_iff_forall_action_eq.1 m _ (inv_mem o)]
end
theorem coordinates_top_sub_mem_origin (w2 : W2) (w3 : W3) : ForAllEllipticModels fun _ _ _ _ e U => e.x ⊤ - e.x U ∈ e.O ∧ e.y ⊤ - e.y U ∈ e.O := by
  intro p _ Y T t t' e ab ok U
  induction h : U.toSubgroup.index using Nat.strong_induction_on generalizing U with | _ N ih => ?_
  intro le
  by_cases tp : U.toSubgroup = ⊤
  · simp [tp]
  obtain ⟨d, hd⟩ : ∃ d, d ∉ U.toSubgroup := by simpa [Subgroup.eq_top_iff'] using tp
  have : U.toSubgroup.Normal := .of_commutator_le _ ((le_inf (Abelianization.commutator_subset_ker t) (Abelianization.commutator_subset_ker t')).trans le)
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hn : ∀ i, d ^ i ∈ U.toSubgroup ↔ orderOf (d : Y.Q ⧸ U.toSubgroup) ∣ i := fun i => by rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  obtain ⟨n, en⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos (d : Y.Q ⧸ U.toSubgroup)).ne'
  rw [en] at hn
  let U' : OpenSubgroup Y.Q := ⟨U.toSubgroup ⊔ Subgroup.zpowers d, Subgroup.isOpen_mono le_sup_left U.isOpen⟩
  obtain ⟨i1, i2⟩ := ih _ (h ▸ Subgroup.index_strictAnti (left_lt_sup.2 fun l => hd (l (Subgroup.mem_zpowers d)))) U' rfl (le.trans le_sup_left)
  obtain ⟨c, s⟩ := (w3 p Y T t t' e ab ok U le d _ U'.toSubgroup n.succ_ne_zero hn rfl).1
  have s' := congrArg (fun z => e.D z / 2) s
  have y2 : ∀ g, T.af g (e.D (e.x U)) / 2 = T.af g (e.y U) := fun g => by rw [El.y, map_div₀, map_ofNat]
  simp only [map_sub, map_sum, ok.2.1, Derivation.map_algebraMap, sub_div, sum_div, y2, zero_div] at s'
  have r : ∀ i ∈ range n, T.af (d ^ (i + 1)) (e.x U) ∈ e.O ∧ T.af (d ^ (i + 1)) (e.y U) ∈ e.O := fun i m => by
    have v := isPlace_translate_by (d ^ (i + 1))⁻¹ ok.1
    have := (ok.2.2 U le).2.2.2.2.2 _ v fun z => absurd (Nat.le_of_dvd i.succ_pos ((hn _).1 (inv_mem_iff.1 ((((w2 p Y T t t' e ab ok U le).2.2 _).1 _ ok.1).1.1 z)))) (by simpa using m)
    simpa only [mem_translate_iff_action_inv_mem, inv_inv] using And.intro (mem_place_of_valuation_sub_lt_one v this.1) (mem_place_of_valuation_sub_lt_one v this.2)
  rw [sum_range_succ', pow_zero, map_one, RingAut.one_apply] at s s'
  constructor
  · convert sub_mem (add_mem i1 (sum_mem fun i m => (r i m).1)) (ok.1.2 _ (isAlgebraic_algebraMap c)) using 1
    linear_combination -s
  · convert add_mem i2 (sum_mem fun i m => (r i m).2) using 1
    rw [El.y.eq_1 e U'.toSubgroup]
    linear_combination -s'
theorem discr_ne_zero_and_two_torsion_values (w2 : W2) : ForAllEllipticModels fun _ _ _ _ e U => (e.f U).discr ≠ 0 ∧ ∀ i, e.w U (e.E i) = 0 := by
  intro p _ Y T t t' e ab ok U le
  obtain ⟨-, -, -, u0, pe, -⟩ := ok.2.2 U le
  have o := fun i => ((w2 p Y T t t' e ab ok U le).1 _ _).2 ⟨_, (pe i).1, (pe i).2, rfl, rfl⟩
  refine ⟨(o 0).2.1, fun i => pow_eq_zero_iff two_ne_zero |>.1 ((o i).2.2.trans ?_)⟩
  fin_cases i <;> simp [Cubic.toPoly, El.f, u0] <;> ring
theorem w6_of (w2 : W2) (w3 : W3) : W6 := by
  intro p _ Y T t t' e ab ok U le γ cs gx gy gl np
  obtain ⟨ad, on, xo, u0, pe, sm⟩ := ok.2.2 U le
  obtain ⟨ad', -, xo', u0', pe', sm'⟩ := ok.2.2 ⊤ le_top
  have w0 := (discr_ne_zero_and_two_torsion_values w2 p Y T t t' e ab ok U le).2
  have d0 := (discr_ne_zero_and_two_torsion_values w2 p Y T t t' e ab ok ⊤ le_top).1
  obtain ⟨ux, uy⟩ := coordinates_top_sub_mem_origin w2 w3 p Y T t t' e ab ok U le
  obtain ⟨a1, a2, -⟩ := w2 p Y T t t' e ab ok U le
  rw [OpenSubgroup.toSubgroup_top] at ad' xo' u0' pe' sm' d0
  generalize U.toSubgroup = U at *
  have xl : e.x U ∈ fx (Qb p) T.af U := ad ▸ subset_adjoin _ _ (by simp)
  have yl : e.y U ∈ fx (Qb p) T.af U := ad ▸ subset_adjoin _ _ (by simp)
  have tl : ∀ a ∈ fx (Qb p) T.af ⊤, a ∈ fx (Qb p) T.af U := fun a m => mem_fixed_iff_forall_action_eq.2 fun d _ => mem_fixed_iff_forall_action_eq.1 m d trivial
  have xl' := tl (e.x ⊤) (ad' ▸ subset_adjoin _ _ (by simp))
  have yl' := tl (e.y ⊤) (ad' ▸ subset_adjoin _ _ (by simp))
  choose g hg using fun c => (cs _).2 ⟨c, rfl⟩
  have pl : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) (V.comap γ.toRingHom) := fun V => isPlace_comap_ringEquiv γ fun c => ⟨_, hg c⟩
  have go : ∀ a ∈ fx (Qb p) T.af U, γ a ∈ e.O ↔ a ∈ e.O := fun a m =>
    mem_iff_mem_of_conjugate_of_fixed (V' := e.O.comap γ.toRingHom) (by_contra fun n => np (mem_place_of_valuation_sub_lt_one (pl _ ok.1) (sm _ (pl _ ok.1) n).1 :)) m
  have gv : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U e.O V → ¬ PlaceRelationOverLayer T U e.O (V.comap γ.toRingHom) := fun V v n c => by
    obtain ⟨a, ea⟩ := γ.surjective (e.x U)
    have m := (gl a).1 (ea ▸ xl)
    exact xo (ea ▸ (go a m).2 ((mem_iff_mem_of_conjugate_of_fixed c m).1 (show γ a ∈ V from ea ▸ mem_place_of_valuation_sub_lt_one v (sm V v n).1)))
  have key : ∀ a a', a ∈ fx (Qb p) T.af U → a' ∈ fx (Qb p) T.af U → γ a' = a' → a' - a ∈ e.O → (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U e.O V → a ∈ V) → ∃ c, γ a = a + algebraMap (Qb p) _ c := fun a a' m m' f u r => by
    refine (exists_eq_algebraMap_of_mem_places (a := γ a - a) fun V v => ?_).imp fun c => sub_eq_iff_eq_add'.1
    by_cases c : PlaceRelationOverLayer T U e.O V
    · rw [mem_iff_mem_of_conjugate_of_fixed c (sub_mem ((gl a).2 m) m)]
      have := sub_mem u ((go _ (sub_mem m' m)).2 u)
      rwa [map_sub, f, sub_sub_sub_cancel_left] at this
    · exact sub_mem (r _ (pl V v) (gv V v c)) (r V v c)
  obtain ⟨β, ex⟩ := key _ _ xl xl' gx ux fun V v n => mem_place_of_valuation_sub_lt_one v (sm V v n).1
  obtain ⟨c, ey⟩ := key _ _ yl yl' gy uy fun V v n => mem_place_of_valuation_sub_lt_one v (sm V v n).2
  obtain rfl : c = 0 := eq_zero_of_add_algebraMap_sq_eq_aeval (C (g (e.f U).a) * (X + C β) ^ 3 + C (g (e.f U).b) * (X + C β) ^ 2 + C (g (e.f U).c) * (X + C β) + C (g (e.f U).d)) (fun h => xo (ok.1.2 _ h)) on (by
    rw [← ey, ← map_pow, on.2.2]
    simp [Cubic.toPoly, Cubic.map, hg, ex])
  rw [map_zero, add_zero] at ey
  refine ⟨?_, ey⟩
  have v : IsPlaceTrivialOnConstants (Qb p) ((e.E 0).comap γ.symm.toRingHom) := isPlace_comap_ringEquiv _ (fun c => (cs _).1 ⟨c, γ.apply_symm_apply _⟩) (pe 0).1
  have s : ∀ a, (e.E 0).valuation (a - algebraMap (Qb p) _ 0) < 1 → ((e.E 0).comap γ.symm.toRingHom).valuation (γ a - algebraMap (Qb p) _ 0) < 1 := fun a h => by
    rw [map_zero, sub_zero, valuation_lt_one_iff_eq_zero_or_inv_notMem₈] at h ⊢
    exact h.imp (fun z => by rw [z, map_zero]) fun n m => n (by simpa [ValuationSubring.mem_comap] using m)
  generalize (e.E 0).comap γ.symm.toRingHom = V at v s
  have s1 := s _ (u0 ▸ (sm _ (pe 0).1 (pe 0).2).1)
  have s2 := s _ (w0 0 ▸ (sm _ (pe 0).1 (pe 0).2).2)
  have s3 := s _ (u0' ▸ (sm' _ (pe' 0).1 (pe' 0).2).1)
  rw [ey] at s2
  rw [gx] at s3
  have n : ¬ PlaceRelationOverLayer T U e.O V := fun c => xo' ((mem_iff_mem_of_conjugate_of_fixed c xl').1 (mem_place_of_valuation_sub_lt_one v s3))
  have e1 : e.u U V = -β := place_constant_unique v (sm V v n).1 (by simpa [ex] using s1)
  have e2 := place_constant_unique v (sm V v n).2 s2
  have o := ((a1 _ _).2 ⟨V, v, n, rfl, e2⟩).2.2
  have k : ∀ i, e.u U V = e.u U (e.E i) → e.u ⊤ (e.E i) = 0 := fun i h => by
    refine place_constant_unique (pe i).1 (sm' _ (pe' i).1 (pe' i).2).1 ?_
    rw [map_zero, sub_zero, valuation_lt_one_iff_eq_zero_or_inv_notMem₈] at s3 ⊢
    rwa [mem_iff_mem_of_conjugate_of_fixed ((a2 _ _ v (pe i).1 n (pe i).2).2 ⟨h, e2.trans (w0 i).symm⟩) (inv_mem xl')]
  have z : e.u U V * ((e.u U V - e.u U (e.E 1)) * (e.u U V - e.u U (e.E 2))) = 0 := by
    simp [Cubic.toPoly, El.f, -mul_eq_zero] at o
    linear_combination -o
  simp only [mul_eq_zero, sub_eq_zero] at z
  rcases z with z | z | z
  · rw [ex, neg_eq_zero.1 (e1.symm.trans z), map_zero, add_zero]
  · exact absurd (by simp [Cubic.discr, El.f, k _ z]) d0
  · exact absurd (by simp [Cubic.discr, El.f, k _ z]) d0
end ProPGrothendieck.CurveTowers.U

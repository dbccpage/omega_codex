import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open IntermediateField Polynomial
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
structure isRationalPlace (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω) : Prop where
  hk : ∀ a, algebraMap k Ω a ∈ W
  hr : ∀ f ∈ W, ∃ a, W.valuation (f - algebraMap k Ω a) < 1
  ha : ∀ π, π ≠ 0 → W.valuation π < 1 → ∀ y : Ω, IsAlgebraic (Algebra.adjoin k {π}) y
def isUniformizerOn (L : IntermediateField k Ω) (W : ValuationSubring Ω) (π : Ω) : Prop :=
  π ∈ L ∧ π ≠ 0 ∧ W.valuation π < 1 ∧ ∀ f ∈ L, W.valuation f < 1 → W.valuation f ≤ W.valuation π
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₃ (V : ValuationSubring Ω) (x : Ω) : V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
theorem mem_valuationSubring_of_mem_adjoin_singleton {A : Type} [CommRing A] [Algebra A Ω] (h : ∀ a, algebraMap A Ω a ∈ W) {r x : Ω} (m : r ∈ W) (o : x ∈ Algebra.adjoin A {r}) : x ∈ W := by
  induction o using Algebra.adjoin_induction with
  | mem y e => exact e ▸ m
  | algebraMap a => exact h a
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
theorem valuation_algebraMap_eq_one_of_rationalPlace (g : isRationalPlace k W) {a : k} (o : a ≠ 0) : W.valuation (algebraMap k Ω a) = 1 :=
  ((W.valuation_le_one_iff _).2 (g.hk a)).eq_of_not_lt fun l => ((valuation_lt_one_iff_eq_zero_or_inv_notMem₃ ..).1 l).elim (by simpa using o) fun n => n (by simpa using g.hk a⁻¹)
theorem exists_valuation_eq_pow_of_mem_adjoin (g : isRationalPlace k W) {π a : Ω} (l : W.valuation π < 1) (m : a ∈ Algebra.adjoin k {π}) (o : a ≠ 0) : ∃ n, W.valuation a = W.valuation π ^ n := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨q, rfl⟩ := m
  have q0 : q ≠ 0 := by rintro rfl; simp at o
  obtain ⟨r, e, d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q q0 0
  refine ⟨q.rootMultiplicity 0, ?_⟩
  have u : W.valuation (aeval π r) = 1 := by
    rw [← X_mul_divX_add r, map_add, map_mul, aeval_X, aeval_C, W.valuation.map_add_eq_of_lt_right, valuation_algebraMap_eq_one_of_rationalPlace g]
    · simpa [X_dvd_iff] using d
    rw [valuation_algebraMap_eq_one_of_rationalPlace g (by simpa [X_dvd_iff] using d), map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (mem_valuationSubring_of_mem_adjoin_singleton g.hk ((W.valuation_le_one_iff _).1 l.le) (aeval_mem_adjoin_singleton k π)))).trans_lt l
  change W.valuation (aeval π q) = _
  conv_lhs => rw [e]
  simp [u]
theorem exists_valuation_pow_le_of_isRationalPlace (g : isRationalPlace k W) {π f : Ω} (p0 : π ≠ 0) (l : W.valuation π < 1) (o : f ≠ 0) : ∃ n, W.valuation π ^ n ≤ W.valuation f := by
  by_cases m : f ∈ W
  · obtain ⟨t, a, r, b, e⟩ := (g.ha π p0 l f).exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero o)
    obtain ⟨n, h⟩ := exists_valuation_eq_pow_of_mem_adjoin g l r.2 (by simpa using b)
    refine ⟨n, ?_⟩
    rw [← h, show r.1 = f * t from e.symm, map_mul]
    exact mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (mem_valuationSubring_of_mem_adjoin_singleton (fun c => mem_valuationSubring_of_mem_adjoin_singleton g.hk ((W.valuation_le_one_iff _).1 l.le) c.2) m a))
  · exact ⟨0, by simpa using (not_le.1 (mt (W.valuation_le_one_iff _).1 m)).le⟩
theorem ringHom_fixes_of_fixes_uniformizer (g : isRationalPlace k W) {L : IntermediateField k Ω} {π : Ω} (h : isUniformizerOn L W π) (s : Ω →+* Ω) (s1 : ∀ a, s (algebraMap k Ω a) = algebraMap k Ω a)
    (s2 : s π = π) (s3 : ∀ x ∈ W, s x ∈ W) : ∀ x ∈ L, s x = x := by
  obtain ⟨a, b, c, d⟩ := h
  have vp : 0 < W.valuation π := (Valuation.pos_iff _).2 b
  have A : ∀ n, ∀ x ∈ L, x ∈ W → W.valuation (s x - x) ≤ W.valuation π ^ n := fun n => by
    induction n with
    | zero => exact fun x _ m => by simpa using sub_mem (s3 x m) m
    | succ n ih =>
      intro x u m
      obtain ⟨z, hz⟩ := g.hr x m
      have w := sub_mem u (L.algebraMap_mem z)
      have := ih _ (div_mem w a) ((W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (d _ w hz) zero_le))
      rw [map_div₀, map_sub s, s1, s2, ← sub_div, sub_sub_sub_cancel_right, map_div₀, div_le_iff₀ vp] at this
      rwa [pow_succ]
  have B : ∀ x ∈ L, x ∈ W → s x = x := fun x u m => by_contra fun o => by
    obtain ⟨n, e⟩ := exists_valuation_pow_le_of_isRationalPlace g b c (sub_ne_zero.2 o)
    exact (e.trans (A (n + 1) x u m)).not_gt (pow_lt_pow_right_of_lt_one₀ vp c n.lt_succ_self)
  exact fun x u => (W.mem_or_inv_mem x).elim (B x u) fun m => by simpa using B _ (inv_mem u) m
def isLimitOfPolynomialsIn (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω) (π x : Ω) : Prop :=
  x ∈ W ∧ ∀ n, ∃ q ∈ Algebra.adjoin k {π}, W.valuation (x - q) < W.valuation π ^ n
theorem isLimitOfPolynomialsIn_of_mem_adjoin (g : isRationalPlace k W) {π x : Ω} (b : π ≠ 0) (c : W.valuation π < 1) (m : x ∈ Algebra.adjoin k {π}) : isLimitOfPolynomialsIn k W π x :=
  ⟨mem_valuationSubring_of_mem_adjoin_singleton g.hk ((W.valuation_le_one_iff _).1 c.le) m, fun n => ⟨x, m, by simpa using pow_pos ((Valuation.pos_iff _).2 b) n⟩⟩
theorem isUniformizerOn_adjoin_of_isLimitOfPolynomialsIn (g : isRationalPlace k W) {π : Ω} (b : π ≠ 0) (c : W.valuation π < 1) {S : Set Ω} (m : π ∈ adjoin k S) (h : ∀ y ∈ S, isLimitOfPolynomialsIn k W π y) : isUniformizerOn (adjoin k S) W π := by
  have vp : 0 < W.valuation π := (Valuation.pos_iff _).2 b
  have A : ∀ x ∈ Algebra.adjoin k S, isLimitOfPolynomialsIn k W π x := fun x o => by
    induction o using Algebra.adjoin_induction with
    | mem y e => exact h y e
    | algebraMap a => exact isLimitOfPolynomialsIn_of_mem_adjoin g b c (Subalgebra.algebraMap_mem _ a)
    | add x y _ _ u v =>
      refine ⟨add_mem u.1 v.1, fun n => ?_⟩
      obtain ⟨q, q1, q2⟩ := u.2 n
      obtain ⟨r, r1, r2⟩ := v.2 n
      exact ⟨q + r, add_mem q1 r1, by rw [add_sub_add_comm]; exact W.valuation.map_add_lt q2 r2⟩
    | mul x y _ _ u v =>
      refine ⟨mul_mem u.1 v.1, fun n => ?_⟩
      obtain ⟨q, q1, q2⟩ := u.2 n
      obtain ⟨r, r1, r2⟩ := v.2 n
      refine ⟨q * r, mul_mem q1 r1, ?_⟩
      rw [show x * y - q * r = x * (y - r) + r * (x - q) by ring]
      refine W.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
      · exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 u.1)).trans_lt r2
      · exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (isLimitOfPolynomialsIn_of_mem_adjoin g b c r1).1)).trans_lt q2
  have B : ∀ x ∈ Algebra.adjoin k S, x ≠ 0 → ∃ n, W.valuation x = W.valuation π ^ n := fun x o x0 => by
    obtain ⟨n, e⟩ := exists_valuation_pow_le_of_isRationalPlace g b c x0
    obtain ⟨q, q1, q2⟩ := (A x o).2 n
    have t : W.valuation q = W.valuation x := by
      rw [← W.valuation.map_sub_eq_of_lt_left (q2.trans_le e), sub_sub_cancel]
    rw [← t]
    exact exists_valuation_eq_pow_of_mem_adjoin g c q1 fun z => x0 (by simpa [z] using t.symm)
  refine ⟨m, b, c, fun f o l => ?_⟩
  obtain ⟨x, x1, y, y1, rfl⟩ := mem_adjoin_iff_div.1 o
  by_cases e : x / y = 0
  · simp [e]
  obtain ⟨i, hi⟩ := B x x1 (div_ne_zero_iff.1 e).1
  obtain ⟨j, hj⟩ := B y y1 (div_ne_zero_iff.1 e).2
  rw [map_div₀, hi, hj] at l ⊢
  rw [div_lt_one₀ (pow_pos vp j), pow_lt_pow_iff_right_of_lt_one₀ vp c] at l
  rw [div_le_iff₀ (pow_pos vp j), ← pow_succ']
  exact pow_le_pow_of_le_one zero_le c.le l
theorem isLimitOfPolynomialsIn_of_simple_root_via_newton (g : isRationalPlace k W) {π y : Ω} (b : π ≠ 0) (c : W.valuation π < 1) {R : Subalgebra k Ω} (le : R ≤ Algebra.adjoin k {π}) (m : y ∈ W) (P : R[X])
    (z : aeval y P = 0) (u : W.valuation (aeval y (derivative P)) = 1) : isLimitOfPolynomialsIn k W π y := by
  have vp : 0 < W.valuation π := (Valuation.pos_iff _).2 b
  let φ : R →+* W := (algebraMap R Ω).codRestrict W fun a => (isLimitOfPolynomialsIn_of_mem_adjoin g b c (le a.2)).1
  have E : ∀ (Q : R[X]) (w : W), (((Q.map φ).eval w : W) : Ω) = aeval w.1 Q := fun Q w => by
    rw [eval_map]; exact hom_eval₂ Q φ W.subtype w
  refine ⟨m, fun n => ?_⟩
  induction n with
  | zero => obtain ⟨a, e⟩ := g.hr y m; exact ⟨_, Subalgebra.algebraMap_mem _ a, by simpa using e⟩
  | succ n ih =>
    obtain ⟨q, q1, q2⟩ := ih
    have qW := (isLimitOfPolynomialsIn_of_mem_adjoin g b c q1).1
    obtain ⟨t, e⟩ := (P.map φ).binomExpansion ⟨y, m⟩ (⟨q, qW⟩ - ⟨y, m⟩)
    have e := congrArg Subtype.val e
    rw [derivative_map, add_sub_cancel] at e
    push_cast at e
    simp only [E, z] at e
    replace e : aeval q P = -(y - q) * (aeval y (derivative P) - t * (y - q)) := e.trans (by ring)
    have w : W.valuation (aeval q P) = W.valuation (y - q) := by
      rw [e, map_mul, W.valuation.map_sub_eq_of_lt_left (y := t * (y - q)), u, mul_one, Valuation.map_neg]
      rw [u, map_mul]
      exact (mul_le_of_le_one_left' (W.valuation_le_one t)).trans_lt (q2.trans_le (pow_le_one₀ zero_le c.le))
    have a1 : aeval q P ∈ Algebra.adjoin k {π} := by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (le (P.coeff i).2) (pow_mem q1 i)
    have a2 : W.valuation (y - q) ≤ W.valuation π ^ (n + 1) := by
      by_cases o : aeval q P = 0
      · rw [← w, o, map_zero]; exact zero_le
      obtain ⟨j, hj⟩ := exists_valuation_eq_pow_of_mem_adjoin g c a1 o
      rw [← w, hj] at q2 ⊢
      exact pow_le_pow_of_le_one zero_le c.le ((pow_lt_pow_iff_right_of_lt_one₀ vp c).1 q2)
    obtain ⟨a, ha⟩ := g.hr ((y - q) / π ^ (n + 1)) ((W.valuation_le_one_iff _).1 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ a2 zero_le))
    refine ⟨q + algebraMap k Ω a * π ^ (n + 1), add_mem q1 (mul_mem (Subalgebra.algebraMap_mem _ a) (pow_mem (Algebra.self_mem_adjoin_singleton k π) _)), ?_⟩
    rw [← map_pow, ← div_lt_one₀ ((Valuation.pos_iff _).2 (pow_ne_zero _ b)), ← map_div₀]
    convert ha using 2
    field_simp
    ring
theorem exists_isUniformizerOn_adjoin_of_finite (g : isRationalPlace k W) {u : Ω} (b : u ≠ 0) (c : W.valuation u < 1) {S : Set Ω} (fs : S.Finite) (m : u ∈ adjoin k S) : ∃ π, isUniformizerOn (adjoin k S) W π := by
  classical
  by_contra n
  have vp : 0 < W.valuation u := (Valuation.pos_iff _).2 b
  have P := isUniformizerOn_adjoin_of_isLimitOfPolynomialsIn g b c (S := {u}) (mem_adjoin_simple_self k u) fun y e => isLimitOfPolynomialsIn_of_mem_adjoin g b c (Algebra.subset_adjoin e)
  have N : ∀ x : {x // x ∈ adjoin k S ∧ W.valuation u ≤ W.valuation x ∧ W.valuation x < 1},
      ∃ y : {x // x ∈ adjoin k S ∧ W.valuation u ≤ W.valuation x ∧ W.valuation x < 1}, W.valuation x.1 < W.valuation y.1 := fun x => by
    by_contra! o
    refine n ⟨x, x.2.1, (Valuation.pos_iff _).1 (vp.trans_le x.2.2.1), x.2.2.2, fun f f1 f2 => ?_⟩
    exact (le_total _ _).elim (fun l => o ⟨f, f1, l, f2⟩) fun l => l.trans x.2.2.1
  choose σ hσ using N
  let x := fun i : ℕ => σ^[i] ⟨u, m, le_rfl, c⟩
  have mo : StrictMono fun i => W.valuation (x i).1 := strictMono_nat_of_lt_succ fun i => by
    simp only [x, Function.iterate_succ_apply']; exact hσ _
  have := fs.to_subtype
  have fd := finiteDimensional_adjoin (K := k⟮u⟯) (S := S) fun y _ => (isAlgebraic_adjoin_iff.2 (g.ha u b c y)).isIntegral
  have le : adjoin k S ≤ (adjoin k⟮u⟯ S).restrictScalars k := adjoin_le_iff.2 (subset_adjoin _ _)
  have D : ∀ (i j) (a a' : k⟮u⟯), i < j → a ≠ 0 → W.valuation (a * (x i).1) ≠ W.valuation (a' * (x j).1) := fun i j a a' l a0 e => by
    have va : 0 < W.valuation a := (Valuation.pos_iff _).2 (by simpa using a0)
    have vj := vp.trans_le (x j).2.2.1
    rw [map_mul, map_mul] at e
    have t : W.valuation ((a' : Ω) / a) = W.valuation (x i).1 / W.valuation (x j).1 := by
      rw [map_div₀, div_eq_div_iff va.ne' vj.ne', ← e, mul_comm]
    have := P.2.2.2 _ (div_mem a'.2 a.2) (by rw [t, div_lt_one₀ vj]; exact mo l)
    rw [t, div_le_iff₀ vj] at this
    exact ((x i).2.2.1.trans this).not_gt (mul_lt_of_lt_one_right vp (x j).2.2.2)
  refine Module.Finite.not_linearIndependent_of_infinite (R := k⟮u⟯) (fun i : ℕ => (⟨(x i).1, le (x i).2.1⟩ : adjoin k⟮u⟯ S)) ?_
  refine LinearIndependent.of_comp (adjoin k⟮u⟯ S).val.toLinearMap (linearIndependent_iff'.2 fun s a z i hi => by_contra fun o => ?_)
  replace z : ∑ i ∈ s, (a i : Ω) * (x i).1 = 0 := z
  obtain ⟨j, j1, j2⟩ := s.exists_max_image (fun i => W.valuation ((a i : Ω) * (x i).1)) ⟨i, hi⟩
  have po : 0 < W.valuation ((a j : Ω) * (x j).1) := lt_of_lt_of_le (by
    rw [map_mul]; exact mul_pos ((Valuation.pos_iff _).2 (by simpa using o)) (vp.trans_le (x i).2.2.1)) (j2 i hi)
  rw [← W.valuation.map_sum_eq_of_lt (f := fun i => (a i : Ω) * (x i).1) j1, z, map_zero] at po
  · exact po.false
  intro l hl
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hl
  refine (j2 l hl.1).lt_of_ne fun e => ?_
  rcases lt_or_gt_of_ne hl.2 with t | t
  · exact D l j _ _ t (fun w => by simp [← e, w] at po) e
  · exact D j l _ _ t (fun w => by simp [w] at po) e.symm
theorem comap_eq_comap_of_valuation_lt_one (g : isRationalPlace k W) {V : ValuationSubring Ω} {L : IntermediateField k Ω} {π : Ω} (a : π ∈ L) (b : π ≠ 0) (c : V.valuation π < 1)
    (h : ∀ f ∈ L, V.valuation f < 1 → W.valuation f < 1) : W.comap (algebraMap L Ω) = V.comap (algebraMap L Ω) := by
  have A : ∀ f ∈ L, W.valuation f < 1 → V.valuation f < 1 := fun f m l => by_contra fun o => by
    have f0 : f ≠ 0 := by rintro rfl; simp at o
    obtain ⟨n, e⟩ := exists_valuation_pow_le_of_isRationalPlace g f0 l b
    have := h _ (div_mem a (pow_mem m n)) (by
      rw [map_div₀, map_pow, div_lt_one₀ (pow_pos ((Valuation.pos_iff _).2 f0) n)]; exact c.trans_le (one_le_pow₀ (not_lt.1 o)))
    rw [map_div₀, map_pow, div_lt_one₀ (pow_pos ((Valuation.pos_iff _).2 f0) n)] at this
    exact this.not_ge e
  ext f
  have := Iff.intro (h _ (inv_mem f.2)) (A _ (inv_mem f.2))
  by_cases z : f = 0
  · simp [z]
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₃, valuation_lt_one_iff_eq_zero_or_inv_notMem₃] at this
  simpa [z, not_iff_not] using this.symm
theorem exists_aeval_eq_zero_and_aeval_derivative_ne_zero [CharZero Ω] {R : Subalgebra k Ω} {y : Ω} (h : IsAlgebraic R y) : ∃ P : R[X], aeval y P = 0 ∧ aeval y (derivative P) ≠ 0 := by
  obtain ⟨P, ⟨a, b⟩, c⟩ := (measure fun P : R[X] => P.natDegree).wf.has_min {P | P ≠ 0 ∧ aeval y P = 0} h
  have d : P.natDegree ≠ 0 := fun e => a (by rw [eq_C_of_natDegree_eq_zero e] at b ⊢; simpa using b)
  exact ⟨P, b, fun e => c _ ⟨mt derivative_eq_zero.1 d, e⟩ (natDegree_derivative_lt d)⟩
theorem exists_valuation_lt_one_avoiding_places [Infinite k] (hk : ∀ a, algebraMap k Ω a ∈ W) {Z : Set (ValuationSubring Ω)} (fz : Z.Finite)
    (h : ∀ O ∈ Z, (∀ a, algebraMap k Ω a ∈ O) ∧ ∃ f, W.valuation f < 1 ∧ ¬ O.valuation f < 1) : ∃ f, W.valuation f < 1 ∧ ∀ O ∈ Z, ¬ O.valuation f < 1 := by
  let M : ∀ O : ValuationSubring Ω, (∀ a, algebraMap k Ω a ∈ O) → Submodule k Ω := fun O o =>
    ⟨⟨⟨{f | O.valuation f < 1}, O.valuation.map_add_lt⟩, by simp⟩, fun a f m => by
      change O.valuation _ < 1
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o a))).trans_lt m⟩
  have := fz.to_subtype
  obtain ⟨x, e⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun O : Z => (M O (h O O.2).1).comap (M W hk).subtype) fun O e => by
    obtain ⟨f, a, b⟩ := (h O O.2).2
    exact b (e.ge (Submodule.mem_top (x := ⟨f, a⟩)))
  exact ⟨x, x.2, fun O o => e ⟨O, o⟩⟩
end ProPGrothendieck.SenTheoryCharts

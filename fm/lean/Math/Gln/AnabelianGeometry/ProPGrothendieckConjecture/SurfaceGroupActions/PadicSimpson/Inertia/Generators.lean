import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.KummerRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.TameCovers

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem exists_algEquiv_forall_of_finite_stages {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (R : ℕ → E → E → Prop)
    (h : ∀ m, ∃ s : E ≃ₐ[F] E, ∀ k ≤ m, ∀ x, R k x (s x)) : ∃ s : E ≃ₐ[F] E, ∀ k x, R k x (s x) := by
  have cl : ∀ (x : E) (P : E → Prop), IsClosed {s : E ≃ₐ[F] E | P (s x)} := fun x P => by
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun g hg => ⟨_, fun s hs => ?_, (stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul g⁻¹), by simp⟩)
    have : s x = g x := by simpa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] using hs
    exact fun k => hg (show P (g x) from this ▸ k)
  have c2 : ∀ m, IsClosed {s : E ≃ₐ[F] E | ∀ k ≤ m, ∀ x, R k x (s x)} := fun m => by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => cl _ _
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun m => {s : E ≃ₐ[F] E | ∀ k ≤ m, ∀ x, R k x (s x)}) (fun m s hs k hk => hs k (hk.trans m.le_succ)) h (c2 0).isCompact c2
  exact ⟨s, fun k => Set.mem_iInter.1 hs k k le_rfl⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {V : X.ValuationRings} {M : IntermediateField (Qb p) X.Ω} {u : X.Ω}
theorem exists_valuation_eq_uniformizer_zpow (v : IsPlaceTrivialOnConstants ℚ_[p] V) (h : isUniformizerOn M V u) {f : X.Ω} (m : f ∈ M) (f0 : f ≠ 0) : ∃ k : ℤ, V.valuation f = V.valuation u ^ k := by
  obtain ⟨a, b, c, d⟩ := h
  have vp : 0 < V.valuation u := (Valuation.pos_iff _).2 b
  have A : ∀ n : ℕ, ∀ f ∈ M, V.valuation f ≤ 1 → V.valuation u ^ n ≤ V.valuation f → ∃ k : ℤ, V.valuation f = V.valuation u ^ k := fun n => by
    induction n with
    | zero => exact fun f _ l k => ⟨0, by simpa using l.antisymm (by simpa using k)⟩
    | succ n ih =>
      intro f m l k
      rcases l.eq_or_lt with e | l
      · exact ⟨0, by simpa using e⟩
      obtain ⟨i, e⟩ := ih _ (div_mem m a) (by rw [map_div₀]; exact div_le_one_of_le₀ (d _ m l) zero_le) (by rwa [map_div₀, le_div_iff₀ vp, ← pow_succ])
      exact ⟨i + 1, by rw [zpow_add_one₀ vp.ne', ← e, map_div₀, div_mul_cancel₀ _ vp.ne']⟩
  have B : ∀ f ∈ M, f ≠ 0 → f ∈ V → ∃ k : ℤ, V.valuation f = V.valuation u ^ k := fun f m z l =>
    (exists_valuation_pow_le_of_isRationalPlace (isRationalPlace_of_place v) b c z).elim fun n => A n f m ((V.valuation_le_one_iff _).2 l)
  refine (V.mem_or_inv_mem f).elim (B f m f0) fun l => ?_
  obtain ⟨k, e⟩ := B _ (inv_mem m) (inv_ne_zero f0) l
  exact ⟨-k, by rw [zpow_neg, ← e, map_inv₀, inv_inv]⟩
theorem valuation_sub_le_valuation_uniformizer_sub (v : IsPlaceTrivialOnConstants ℚ_[p] V) (h : isUniformizerOn M V u) {s : X.Au} (hs : ∀ a, s (X.c a) = X.c a) (e : s • V = V) {f : X.Ω} (m : f ∈ M) (l : f ∈ V) :
    V.valuation (s f - f) ≤ V.valuation (s u - u) := by
  obtain ⟨a, b, c, d⟩ := h
  have vp : 0 < V.valuation u := (Valuation.pos_iff _).2 b
  have s3 := fun x => (smul_valuationSubring_eq_iff₂.1 e x).2
  have A : ∀ n, ∀ x ∈ M, x ∈ V → V.valuation (s x - x) ≤ max (V.valuation (s u - u)) (V.valuation u ^ n) := fun n => by
    induction n with
    | zero => exact fun x _ m => le_max_of_le_right (by simpa using sub_mem (s3 x m) m)
    | succ n ih =>
      intro x k m
      have w := sub_mem k (M.algebraMap_mem (X.ev V x))
      have g := (V.valuation_le_one_iff ((x - X.c (X.ev V x)) / u)).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (d _ w (valuation_sub_placeValue_lt_one v m)) zero_le)
      have := ih _ (div_mem w a) g
      rw [← c_eq_algebraMap₂] at this
      generalize hy : (x - X.c (X.ev V x)) / u = y at g this
      rw [div_eq_iff b, sub_eq_iff_eq_add] at hy
      rw [show s x - x = (s u - u) * s y + u * (s y - y) by rw [hy, map_add, map_mul, hs]; ring]
      refine V.valuation.map_add_le ?_ ?_ <;> rw [map_mul]
      · exact le_max_of_le_left (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (s3 _ g)))
      · rcases le_max_iff.1 this with t | t
        · exact le_max_of_le_left ((mul_le_of_le_one_left' c.le).trans t)
        · exact le_max_of_le_right (by rw [pow_succ']; exact mul_le_mul_right t _)
  by_cases o : s f - f = 0
  · simp [o]
  obtain ⟨n, k⟩ := exists_valuation_pow_le_of_isRationalPlace (isRationalPlace_of_place v) b c o
  exact (le_max_iff.1 (A (n + 1) f m l)).resolve_right ((pow_lt_pow_right_of_lt_one₀ vp c n.lt_succ_self).trans_le k).not_ge
theorem mem_fx_of_fixes_uniformizer (v : IsPlaceTrivialOnConstants ℚ_[p] V) (h : isUniformizerOn M V u) {s : X.Au} (hs : ∀ a, s (X.c a) = X.c a) (e : s • V = V) (f : s u = u) : s ∈ X.PointwiseFixingSubgroup M :=
  mem_Fx_iff_forall_apply_eq.2 (ringHom_fixes_of_fixes_uniformizer (isRationalPlace_of_place v) h (s : X.Ω →+* X.Ω) hs f fun x o => (smul_valuationSubring_eq_iff₂.1 e x).2 o)
theorem fixes_uniformizer_of_fixes_root (v : IsPlaceTrivialOnConstants ℚ_[p] V) (h : isUniformizerOn M V u) {s : X.Au} (hs : ∀ a, s (X.c a) = X.c a) (e : s • V = V) {r : X.Ω} {n : ℕ} (n0 : n ≠ 0) (m : r ^ n ∈ M)
    (k : V.valuation u = V.valuation r) (f : s r = r) : s u = u := by
  have b := h.2.1
  have r0 : r ≠ 0 := by rintro rfl; simp [b] at k
  obtain ⟨q1, q2⟩ := ab_one (y := u) (k := 1) v r0 (by simpa using k) (mem_Fx_insert_Cs_iff.2 ⟨f, hs⟩) e
  have y1 : V.valuation (u ^ n / r ^ n) = 1 := by rw [map_div₀, map_pow, map_pow, k, div_self (by simp [r0])]
  have := valuation_sub_le_valuation_uniformizer_sub v h hs e (div_mem (pow_mem h.1 n) m) ((V.valuation_le_one_iff _).1 y1.le)
  generalize hq : s u / u = q at q1 q2
  rw [div_eq_iff b] at hq
  have g : V.valuation (∑ i ∈ Finset.range n, q ^ i) = 1 := (valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨sum_mem fun i _ => pow_mem q1 i, by
    rw [place_ev_sum v _ _ fun i _ => pow_mem q1 i, Finset.sum_congr rfl fun i _ => place_ev_pow v q1 i]; simpa [q2] using n0⟩
  rw [show s (u ^ n / r ^ n) - u ^ n / r ^ n = u ^ n / r ^ n * ((∑ i ∈ Finset.range n, q ^ i) * (q - 1)) by rw [geom_sum_mul, map_div₀, map_pow, map_pow, f, hq]; ring,
    map_mul, map_mul, y1, g, one_mul, one_mul, hq, ← sub_one_mul, map_mul] at this
  by_contra o
  exact this.not_gt (mul_lt_of_lt_one_right ((Valuation.pos_iff _).2 fun z => o (by rw [hq, sub_eq_zero.1 z, one_mul])) h.2.2.1)
variable (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (v : IsPlaceTrivialOnConstants ℚ_[p] V)
include ev hp v
theorem exists_inertia_scaling_by_constant {r : X.Ω} (r0 : r ≠ 0) (l : V.valuation r < 1) {b : Qb p} (b0 : b ≠ 0) : ∃ s : X.Au, (∀ a, s (X.c a) = X.c a) ∧ s • V = V ∧ s r = X.c b * r := by
  have t := transcendental_of_valuation_lt_one₂ v r0 l
  obtain ⟨s, s1, s2⟩ := exists_aut_scaling_transcendental_lift t 1 b0
  have w := Pl_smul_valuationSubring v s
  have k := (valuation_smul_apply_lt_one_iff (s := s)).2 l
  rw [s1, map_mul, valuation_c_eq_one w b0, one_mul] at k
  obtain ⟨g, hg, e⟩ := (((ev p X hp).2 r t).2.1 0).2 (s • V) ⟨w, (mem_and_ev_eq_iff_valuation_sub_c_lt_one w).2 (by simpa using k)⟩ V ⟨v, (mem_and_ev_eq_iff_valuation_sub_c_lt_one v).2 (by simpa using l)⟩
  obtain ⟨g1, g2⟩ := mem_Fx_insert_Cs_iff.1 hg
  exact ⟨g * s, fun a => by rw [AlgEquiv.mul_apply, s2, g2]; rfl, by rw [mul_smul, e], by rw [AlgEquiv.mul_apply, s1, map_mul, g1, g2]⟩
theorem exists_inertia_acting_by_roots_of_unity {r : ℕ → X.Ω} (h : ∀ m, r (m + 1) ^ p = r m) (z : r 0 ≠ 0) (l : V.valuation (r 0) < 1) :
    ∃ s ∈ X.PointwiseFixingSubgroup (insert (r 0) X.ConstantField₃), s • V = V ∧ ∀ m, s (r m) = X.c (X.ζ m) * r m := by
  have := isGalois_adjoin_transcendental (transcendental_of_valuation_lt_one₂ v z l)
  obtain ⟨g, hg⟩ := exists_algEquiv_forall_of_finite_stages (F := (Qb p)⟮r 0⟯) (fun k x y => (x = r k → y = X.c (X.ζ k) * r k) ∧ (y ∈ V ↔ x ∈ V)) fun m => by
    obtain ⟨s, s1, s2, s3⟩ := exists_inertia_scaling_by_constant ev hp v (rootTower_ne_zero h z m) (by rwa [← rootTower_pow_pow_eq_initial h m, map_pow, pow_lt_one_iff_of_nonneg zero_le (prime_pow_ne_zero₂ m)] at l) ((X.ep m).1.ne_zero (prime_pow_ne_zero₂ m))
    obtain ⟨g, hg⟩ := mem_pointwiseFixer_iff_exists_algEquiv.1 (mem_Fx_insert_Cs_iff.2 ⟨show s (r 0) = r 0 by rw [← rootTower_pow_pow_eq_initial h m, map_pow, s3, mul_pow, ← map_pow, (X.ep m).1.pow_eq_one, map_one, one_mul], s1⟩)
    refine ⟨g, fun k hk x => hg x ▸ ⟨?_, smul_valuationSubring_eq_iff₂.1 s2 x⟩⟩
    rintro rfl
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [← rootTower_add_pow_pow h k j, ← zeta_add_pow_prime_pow X k j, map_pow, s3, mul_pow, map_pow]
  obtain ⟨s, a, b⟩ := exists_mem_pointwiseFixer_eq_algEquiv g
  exact ⟨s, a, smul_valuationSubring_eq_iff₂.2 fun x => b x ▸ (hg 0 x).2, fun m => b _ ▸ (hg m _).1 rfl⟩
omit ev hp v in
theorem lp_cg : W0 → InertiaGeneration := fun w p _ X hp M t tm ht g V v => by
  have ev : PlaceValuesAndConjugacy := w.2.2.2.2.2.2.1
  have cs : ∀ s ∈ X.PointwiseFixingSubgroup M, ∀ a, s (X.c a) = X.c a := fun s h a => mem_Fx_iff_forall_apply_eq.1 h _ (M.algebraMap_mem a)
  obtain ⟨-, L, ⟨S, rfl⟩, -, -, e⟩ := exists_fg_intermediateField_fx_eq ev hp ht (J := X.PointwiseFixingSubgroup M) (fun s h => mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 h _ tm, cs s h⟩) g
  obtain ⟨y, y1, y2, y3⟩ : ∃ y ∈ M, y ≠ 0 ∧ V.valuation y < 1 := by
    by_cases m : t ∈ V
    · exact ⟨_, sub_mem tm (M.algebraMap_mem _), fun e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, (sub_eq_zero.1 e).symm⟩), valuation_sub_placeValue_lt_one v m⟩
    · exact ⟨_, inv_mem tm, inv_ne_zero fun e => m (e ▸ zero_mem _), Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr (by simpa using m))⟩
  obtain ⟨a, ha⟩ := exists_isUniformizerOn_adjoin_of_finite (isRationalPlace_of_place v) y2 y3 S.finite_toSet (e M tm rfl ▸ y1)
  rw [← e M tm rfl] at ha
  have P : ∀ u, IsUniformiserIn X M V u → isUniformizerOn M V u := fun u h => ⟨h.1, fun z => y2 (by simpa [z] using h.2.2 y y1 y3), h.2⟩
  refine ⟨⟨a, ha.1, ha.2.2⟩, ?_, fun u h => ⟨(P u h).2.1, fun f => exists_valuation_eq_uniformizer_zpow v (P u h), fun x m n k => ⟨fun s r c r0 hr => km_iff_apply_eq_rootOfUnityPadicPow_mul.2 fun i => ?_, fun n0 => ?_⟩⟩⟩
  · obtain ⟨r, rfl, h⟩ := exists_rootTower a
    obtain ⟨s, s1, s2, s3⟩ := exists_inertia_acting_by_roots_of_unity ev hp v h ha.2.1 ha.2.2.1
    obtain ⟨b, c⟩ := mem_Fx_insert_Cs_iff.1 s1
    have f := mem_fx_of_fixes_uniformizer v ha c s2 b
    refine ⟨s, f, s2, fun u m q hu e => ?_⟩
    simpa using apply_eq_pow_mul_of_valuation_pow_eq ev hp v c s2 (y := q) (prime_pow_ne_zero₂ m) (k := 1) (rootTower_ne_zero h ha.2.1 m) (by
      rw [e, rootTower_pow_pow_eq_initial h, zpow_one]; exact (ha.2.2.2 u hu.1 hu.2.1).antisymm (hu.2.2 _ ha.1 ha.2.2.1)) (by rw [e]; exact mem_Fx_iff_forall_apply_eq.1 f u hu.1) (by rwa [rootTower_pow_pow_eq_initial h]) (s3 m)
  · obtain ⟨q, e⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero (prime_pow_ne_zero₂ (p := p) i))
    have := rootOfUnityPadicPow_int_mul (X := X) i n 1
    rw [mul_one, Int.cast_natCast, rootOfUnityPadicPow_one] at this
    rw [this, map_zpow₀]
    exact apply_eq_pow_mul_of_valuation_pow_eq ev hp v (cs s c.1) c.2.1 (x := q) (prime_pow_ne_zero₂ i) (fun z => (P u h).2.1 (by rw [← e, z, zero_pow (prime_pow_ne_zero₂ i)])) (by rw [e, rootTower_pow_pow_eq_initial hr, r0, k, zpow_natCast])
      (by rw [rootTower_pow_pow_eq_initial hr, r0]; exact mem_Fx_iff_forall_apply_eq.1 c.1 x m) (by rw [e]; exact mem_Fx_iff_forall_apply_eq.1 c.1 u h.1) (c.2.2 u i q h e)
  have u0 := (P u h).2.1
  have vr : ∀ r, r ^ n = x → V.valuation u = V.valuation r := fun r e => (pow_left_inj₀ zero_le zero_le n0).1 (by rw [← k, ← e, map_pow])
  have K : ∀ r, r ^ n = x → ∀ s ∈ X.PointwiseFixingSubgroup (insert x X.ConstantField₃), s • V = V → (s ∈ X.PointwiseFixingSubgroup M ↔ s r = r) := fun r e s hs q => by
    obtain ⟨b, c⟩ := mem_Fx_insert_Cs_iff.1 hs
    refine ⟨fun f => ?_, fun f => mem_fx_of_fixes_uniformizer v (P u h) c q (fixes_uniformizer_of_fixes_root v (P u h) c q n0 (e ▸ m) (vr r e) f)⟩
    have fu := mem_Fx_iff_forall_apply_eq.1 f u h.1
    simpa using apply_eq_pow_mul_of_valuation_pow_eq ev hp v c q (y := r) (ξ := 1) n0 (k := 1) u0 (by simp [vr r e]) (by rwa [e]) (by rw [map_pow, fu]) (by rw [fu, one_mul])
  refine ⟨?_, K⟩
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero n0)
  have r0 : r ≠ 0 := fun z => u0 (by simpa [z] using vr r e)
  have x0 : x ≠ 0 := e ▸ pow_ne_zero n r0
  have : (X.PointwiseFixingSubgroup M ⊓ MulAction.stabilizer _ V).subgroupOf (X.PointwiseFixingSubgroup (insert x X.ConstantField₃) ⊓ MulAction.stabilizer _ V) = MulAction.stabilizer _ r := by
    ext s
    exact (and_iff_left s.2.2).trans (K r e s s.2.1 s.2.2)
  rw [Subgroup.relIndex, this, MulAction.index_stabilizer, ← ab_card x0 n0]
  congr 1; ext z
  refine ⟨?_, fun (o : z ^ n = x) => ?_⟩
  · rintro ⟨s, rfl⟩
    change s.1 r ^ n = x
    rw [← map_pow, e, (mem_Fx_insert_Cs_iff.1 s.2.1).1]
  have one : (z / r) ^ n = 1 := by rw [div_pow, o, e, div_self x0]
  obtain ⟨b, hb⟩ := (isAlgebraic_Qb_iff_mem_Cs (X := X) (x := z / r)).1 (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0) (one ▸ isAlgebraic_one))
  obtain ⟨s, s1, s2, s3⟩ := exists_inertia_scaling_by_constant ev hp v r0 (vr r e ▸ h.2.1) (b := b) (by rintro rfl; rw [← hb, map_zero, zero_pow n0] at one; exact zero_ne_one one)
  rw [hb, div_mul_cancel₀ _ r0] at s3
  exact ⟨⟨s, mem_Fx_insert_Cs_iff.2 ⟨by rw [← e, map_pow, s3, o, e], s1⟩, s2⟩, s3⟩
end ProPGrothendieck.PadicSimpsonCocycles

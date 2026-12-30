import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.PrincipalUnits
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.BlockBoundary
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {A B : Fam K} {c : ℕ} {r s s' : ℝ} {f : A.R →+* B.R}

def Grows (x : A.R) (r : ℝ) : Prop := ∃ T : A.Rˣ, T = x ∧ ∃ C > 0, ∀ n : ℤ, ‖(T ^ n).val‖ ≤ C * r ^ n

theorem grows_of {x y : A.R} {Q : ℕ} (Q0 : 0 < Q) (r0 : 0 < r) (e : x * y = 1) (a : ‖x ^ Q‖ ≤ r ^ Q) (b : ‖y ^ Q‖ ≤ r⁻¹ ^ Q) : Grows x r := by
  have k : ∀ {x : A.R} {r : ℝ}, 0 < r → ‖x ^ Q‖ ≤ r ^ Q → ∀ᶠ C in atTop, ∀ n : ℕ, ‖x ^ n‖ ≤ C * r ^ n := fun {x r} r0 a => by
    filter_upwards [(Set.finite_Iio Q).eventually_all.2 fun i _ => eventually_ge_atTop (‖x ^ i‖ / r ^ i)] with C h n
    rw [← n.mod_add_div Q, pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc]
    exact norm_mul_le_of_le ((div_le_iff₀ (by positivity)).1 (h _ (n.mod_lt Q0))) (Fam.pow_le a _)
  obtain ⟨C, C0, a, b⟩ := ((eventually_gt_atTop 0).and ((k r0 a).and (k (inv_pos.2 r0) b))).exists
  refine ⟨.mkOfMulEqOne x y e, rfl, C, C0, fun n => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp only [zpow_neg, zpow_natCast, ← inv_pow]
  exacts [a n, b n]

theorem grows_scale {x : A.R} (h : IsScale x) (pos : 0 < ‖x‖) : Grows x ‖x‖ :=
  let ⟨_, e, l⟩ := Fam.exists_inv h pos; grows_of one_pos pos e (by simp) (by simpa)

theorem Grows.holder {x} {k : ℝ} (a : Grows x r) (b : Grows (f x) (r ^ k)) (hf : Continuous f) (r0 : 0 < r) (r1 : r < 1) (k0 : 0 ≤ k) :
    ∃ M > 0, ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ k := by
  obtain ⟨T, rfl, C, C0, a⟩ := a; obtain ⟨T', e, D, D0, b⟩ := b
  obtain rfl : T' = Units.map f T := Units.ext e
  obtain ⟨ε, ε0, h⟩ := Metric.continuous_iff.1 hf 0 1 one_pos
  simp only [map_zero, dist_zero_right] at h
  refine ⟨D * (r⁻¹ * (C / ε)) ^ k, by positivity, fun x => ?_⟩
  obtain rfl | x0 := eq_or_ne x 0; · rw [map_zero, norm_zero]; positivity
  obtain ⟨n, lo, hi⟩ := exists_mem_Ico_zpow (x := C / ε * ‖x‖) (by positivity) ((one_lt_inv₀ r0).2 r1)
  have := mul_le (b (-(n + 1))) (h _ ((norm_mul_le_of_le (a (n + 1)) (le_refl ‖x‖)).trans_lt (by
    rw [inv_zpow] at hi; field_simp at hi; linarith))).le
  rw [← map_zpow, Units.coe_map, MonoidHom.coe_coe, ← map_mul, zpow_neg T, Units.inv_mul_cancel_left, Real.rpow_zpow_comm r0.le,
    ← inv_zpow', zpow_add_one₀ (by positivity), mul_comm _ r⁻¹] at this
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg _), mul_assoc]
  exact this.trans (by gcongr)

def HasCentre₂ (A : Fam K) (s : ℝ) : Prop := ∃ r, 0 < r ∧ r < 1 ∧ centre p (size (StrictBoundaryNorm.gen K)) r = s ∧ Grows (tOf A.δ) r

theorem map_tOf (h : Spec f A.δ B.δ) : f (tOf A.δ) = tOf B.δ := by simp [tOf, h.eq]

theorem HasCentre₂.holder (a : HasCentre₂ A s) (b : HasCentre₂ B s') (hf : Continuous f) (e : f (tOf A.δ) = tOf B.δ) :
    ∃ M > 0, ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ (p : ℝ) ^ (s' - s) := by
  obtain ⟨r, r0, r1, rfl, a⟩ := a; obtain ⟨t, t0, t1, rfl, b⟩ := b
  exact a.holder (by rwa [e, rpow_centre (cyc_gen K).pos r0 r1 t0 t1]) hf r0 r1 (by positivity)

theorem HasCentre₂.map (a : HasCentre₂ A s) (b : ∃ M > 0, ∀ x, ‖f x‖ ≤ M * ‖x‖) (e : f (tOf A.δ) = tOf B.δ) : HasCentre₂ B s := by
  obtain ⟨r, r0, r1, c, T, eT, C, C0, a⟩ := a; obtain ⟨M, M0, b⟩ := b
  exact ⟨r, r0, r1, c, Units.map f T, by simp [eT, e], M * C, by positivity, fun n => by rw [← map_zpow, mul_assoc]; grw [← a]; exact b _⟩

theorem Good.at (h : Good (StrictBoundaryNorm.gen K) c A) : HasCentre₂ A (A.centre (StrictBoundaryNorm.gen K)) := ⟨_, h.pos, h.scale.lt, rfl, grows_scale h.scale h.pos⟩

theorem Good.strict (h : Good (StrictBoundaryNorm.gen K) c A) : Strict c A.δ := ⟨h.scale, h.prime, fun d a b => h.ker d ⟨a, b⟩⟩

theorem size_gen (hp : p ≠ 2) : size (StrictBoundaryNorm.gen K) = ‖(Module.finrank ℚ_[p] K * p : ℚ_[p])‖ := by
  rw [size, StrictBoundaryNorm.norm_gen]; apply StrictBoundaryNorm.norm_pow_sub; exact hp

theorem at_of_level [Nontrivial A.R] (hp : p ≠ 2) {n} (h : Level n A.δ) : HasCentre₂ A (-n) :=
  have pos := norm_pos_iff.2 h.1.unit.ne_zero
  ⟨_, pos, h.1.lt, by rw [size_gen hp, h.2], grows_scale h.1 pos⟩

theorem exists_gauge [Nontrivial A.R] {T V : A.R} (inv : T * V = 1) (nil : Tendsto (fun n : ℕ => T ^ n) atTop (𝓝 0)) (r0 : 0 < r) (r1 : r < 1)
    (c0 : c ≠ 0) {X : A.R → Prop} (pr : X p) (big : ∀ᶠ O in StrictBoundaryNorm.big A.R, ∀ x, X x → V ^ c * x ∈ O) :
    ∃ (B : Fam K) (e : Iso A B), IsScale (e.f T) ∧ ‖e.f T‖ = r ∧ (∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(B.δ u : B.R)‖ ≤ 1) ∧ ∀ x, X x → ‖e.f x‖ ≤ r ^ c := by
  have := FiniteDimensional.proper ℚ_[p] K
  have un := StrictBoundaryNorm.big_monoid (MonoidHom.mrange ((Units.coeHom _).comp (A.δ.toMonoidHom.comp (unitSphereToUnits K))))
    (isCompact_range (Units.continuous_val.comp (A.δ.continuous.comp
      ((Units.isEmbedding_val₀.continuous_iff (f := unitSphereToUnits K)).2 continuous_subtype_val)))).isBounded
  obtain ⟨O, b, big, ball, un, hT⟩ := StrictBoundaryNorm.big_exists (big.and ((StrictBoundaryNorm.big_ball _).and (un.and
    (StrictBoundaryNorm.big_monoid (.powers T) (Metric.isBounded_range_of_tendsto _ nil)))))
  obtain ⟨S, _, e, ul, ce, ce', le, (mul : ∀ x, ‖e T * x‖ = _)⟩ := StrictBoundaryNorm.exists_gauge b ball (.mkOfMulEqOne T V inv) (hT _ (Submonoid.mem_powers T)) nil r0 r1
  have := e.injective.nontrivial
  have eT : ‖e T‖ = r := by simpa [(one_le_norm_one S).antisymm' (by simpa using le 1 O.one_mem)] using mul 1
  have sc : IsScale (e T) := ⟨.map e (.of_mul_eq_one _ inv), eT ▸ r1, eT ▸ mul⟩
  have hX : ∀ x, X x → ‖e x‖ ≤ r ^ c := fun x h => by
    have := mul_le (norm_pow_le' (e T) (Nat.pos_of_ne_zero c0)) (le _ (big x h))
    rwa [← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, inv, one_pow, one_mul, eT] at this
  let _ : Algebra (Unr p) S := (e.toRingHom.comp (algebraMap _ _)).toAlgebra
  have : Coef p S := ⟨ul, (UniformEquiv.mk e.toEquiv (uniformContinuous_addMonoidHom_of_continuous ce)
    (uniformContinuous_addMonoidHom_of_continuous ce')).completeSpace_iff.1 inferInstance, fun u => le _ (ball _ (Coef.norm_le u)),
    by simpa using (hX _ pr).trans_lt (pow_lt_one₀ r0.le r1 c0), sc.unit.unit, sc.lt, sc.mul⟩
  exact ⟨.mk (push e.toRingHom ce A.δ), ⟨e.toRingHom, e.symm.toRingHom, ⟨⟨ce, fun _ => rfl⟩, fun _ => rfl⟩,
    ⟨⟨ce', fun _ => e.left_inv _⟩, fun _ => e.left_inv _⟩, e.left_inv, e.right_inv⟩, sc, eT,
    fun u h => le _ (un _ ⟨⟨u, mem_sphere_zero_iff_norm.2 h⟩, congrArg (fun u => (A.δ u).val) (Units.ext rfl)⟩), hX⟩

theorem exists_good [Nontrivial A.R] (c0 : c ≠ 0) (h : Near c A.δ) : ∃ (B : Fam K) (_ : Iso A B), Good (StrictBoundaryNorm.gen K) c B := by
  obtain ⟨V, inv, big⟩ := StrictBoundaryNorm.near_iff.1 h
  obtain ⟨B, e, sc, eT, un, le⟩ := exists_gauge ((mul_comm _ _).trans inv) (StrictBoundaryNorm.nil A.δ (cyc_gen K).mem) one_half_pos one_half_lt_one c0
    (X := fun x => x = p ∨ ∃ d, Ker d ∧ x = A.t d) (.inl rfl) (big.mono (by rintro O h _ (rfl | ⟨d, k, rfl⟩); exacts [h.1, h.2 d k.1 k.2]))
  rw [map_tOf e.spec] at sc eT; rw [← eT] at le
  exact ⟨B, e, one_half_pos.trans_eq eT.symm, sc, un, map_natCast e.f p ▸ le _ (.inl rfl), fun d k => e.map_t d ▸ le _ (.inr ⟨d, k, rfl⟩)⟩

theorem frob (pr : ‖(p : A.R)‖ ≤ r) {x : A.R} (un : x ∈ A.O) (m : ℕ) : ‖x ^ p ^ m - 1 - (x - 1) ^ p ^ m‖ ≤ r := by
  obtain ⟨z, h⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (⟨x, un⟩ - 1 : A.O) 1 m
  have h := congrArg Subtype.val h; push_cast at h
  exact le_of_eq_of_le (congrArg _ (by linear_combination h)) (mul_le (mul_le pr (sub_le (x := x) un A.one)) (y := z.1) z.2)

theorem near_of_root {W} {i m : ℕ} (hW : tOf A.δ * W = 1) (b : ‖W ^ p ^ (i + m)‖ ≤ r⁻¹) (un : ∀ u ∈ StrictBoundaryNorm.principalUnits₄ K, ‖(A.δ u : A.R)‖ ≤ 1)
    (pr : ‖(p : A.R)‖ ≤ r ^ c) (ker : ∀ d, Ker d → ‖(A.δ d : A.R) ^ p ^ m - 1‖ ≤ r ^ c) : Near c A.δ := by
  have key : ∀ x ∈ A.O, ∀ k ≤ i + m, ‖x ^ p ^ k‖ ≤ r ^ c → ∀ᶠ O in StrictBoundaryNorm.big A.R, W ^ c * x ∈ O := fun x hx k hk l =>
    StrictBoundaryNorm.big_root (NeZero.pos (p ^ (i + m))) ((StrictBoundaryNorm.big_ball _).mono fun _ h => h _ (by
      rw [mul_pow, pow_right_comm, ← pow_mul_pow_sub x (Nat.pow_le_pow_right (NeZero.pos p) hk)]
      exact Fam.cancel b (mul_le l (A.O.pow_mem hx _))))
  obtain ⟨t, sub, fin, cov⟩ := ((StrictBoundaryNorm.isCompact_prin_of_finiteDimensional.inter_right (isClosed_eq (map_continuous (nm (K := K))) (continuous_const (y := 1)))).image
    (f := fun d => W ^ c * (A.δ d - 1)) (by fun_prop)).finite_cover_balls one_pos
  refine StrictBoundaryNorm.near_iff.2 ⟨W, (mul_comm _ _).trans hW, ?_⟩
  have : ∀ᶠ O in StrictBoundaryNorm.big A.R, ∀ x ∈ t, x ∈ O := fin.eventually_all.2 fun x h => by
    obtain ⟨d, k, rfl⟩ := sub h
    exact key _ (sub_le (un d k.1) A.one) m le_add_self (Pow.sub_le (ker d k) (frob pr (un d k.1) m) (by ring))
  filter_upwards [this, StrictBoundaryNorm.big_ball _, key p (natCast_mem _ p) 0 (by omega) (by simpa)] with O h ball pr
  refine ⟨pr, fun d a b => ?_⟩
  obtain ⟨x, hx, l⟩ := Set.mem_iUnion₂.1 (cov ⟨d, ⟨a, b⟩, rfl⟩)
  simpa using add_mem (ball _ (mem_ball_iff_norm.1 l).le) (h x hx)

theorem root_scale (hp : p ≠ 2) {g v : Kˣ} (hg : Cyc g) (hv : Cyc v) {i m : ℕ} (e : size (g ^ p ^ i) = size v) (un : ‖(A.δ g : A.R)‖ ≤ 1)
    (sc : IsScale ((A.δ v : A.R) ^ p ^ m - 1)) (er : ‖(A.δ v : A.R) ^ p ^ m - 1‖ = r) {ε : ℝ} (ε0 : 0 < ε) (lt : ε < r) (pr : ‖(p : A.R)‖ ≤ ε)
    (ker : ∀ d, Ker d → ‖(A.δ d : A.R) ^ p ^ m - 1‖ ≤ ε) : ∃ W, A.t g * W = 1 ∧ ‖A.t g ^ p ^ (i + m)‖ ≤ r ∧ ‖W ^ p ^ (i + m)‖ ≤ r⁻¹ := by
  have hu : Cyc (g ^ p ^ i) := ⟨pow_mem hg.mem _, e ▸ hv.pos⟩
  have up := hv.le hp hu.mem e.le (A.δ ^ p ^ m) (ε0.trans lt) (er ▸ sc.lt.le) (by simpa using er.le) fun d k => by simpa using (ker d k).trans lt.le
  obtain ⟨n, d, k, ap⟩ := hu.approx hp hv.mem e.ge (A.δ ^ p ^ m) ε0
  simp only [ContinuousMonoidHom.pow_apply] at up ap
  simp only [map_pow, Units.val_pow_eq_pow_val, ← pow_mul _ (p ^ i), ← pow_add] at up ap
  have fr : ‖(A.δ g : A.R) ^ p ^ (i + m) - 1 - A.t g ^ p ^ (i + m)‖ ≤ ε := frob pr un _
  have pw := fun j => A.O.pow_mem (A.O.pow_mem un (p ^ (i + m))) j
  have y1 := A.O.sum_mem (t := .range n) fun j _ => pw j
  have geo := geom_sum_mul ((A.δ g : A.R) ^ p ^ (i + m)) n
  generalize ∑ j ∈ Finset.range n, ((A.δ g : A.R) ^ p ^ (i + m)) ^ j = y at y1 geo
  obtain ⟨sc', er'⟩ := StrictBoundaryNorm.scale_of_close (y := A.t g ^ p ^ (i + m) * y) sc (by
    rw [er, norm_sub_rev]
    exact (Pow.add_le (add_le ap (mul_le (ker d k) (pw n))) (mul_le fr y1) (by linear_combination -geo)).trans_lt lt)
  rw [er] at er'
  obtain ⟨z, inv, l⟩ := Fam.exists_inv sc' (er' ▸ ε0.trans lt)
  obtain ⟨W, hW⟩ := ((isUnit_pow_iff (NeZero.ne _)).1 (isUnit_of_mul_isUnit_left sc'.unit)).exists_right_inv
  refine ⟨W, hW, Pow.sub_le up (fr.trans lt.le) (by ring), ?_⟩
  rw [left_inv_eq_right_inv (c := z * y) (pow_mul_pow_eq_one (p ^ (i + m)) ((mul_comm _ _).trans hW)) (by linear_combination inv), ← er']
  exact mul_le l y1

theorem near_and_at_centre_of_tip (hp : p ≠ 2) (U : InertiaSubgroupWithElement K) (c : ℕ) :
    ∃ c', ∀ (A : Fam K) [Nontrivial A.R] (T), U.Near c' T (ofChar A.δ) → Near c A.δ ∧ HasCentre₂ A (U.centre T) := by
  have cy := fun {w : weil K} (h : w.1 ∈ inertia U.L) => StrictBoundaryNorm.cyc_eq (mem_inertia.1 h).2
  have sz : size (recip U.γ) = ‖(cyc U.γ.1 : ℤ_[p]) - 1‖ := by rw [size, ← cy U.mem]; rfl
  have sp := size_pow hp (sz.trans_lt U.lt); have sg := size_pow hp (size_lt (cyc_gen K).mem)
  obtain ⟨M, cop, v, ev⟩ := Vec.CoefficientExtension₂.teich p (u := recip U.γ) ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne').1
    ((norm_recip U.γ).trans (by simp [(mem_inertia.1 U.mem).2])))
  have : NeZero M := ⟨by rintro rfl; exact (Fact.out : p.Prime).ne_one (by simpa using cop)⟩
  rw [div_pow, div_eq_one] at ev
  have hv : ∀ j : ℕ, Cyc (recip U.γ ^ (M * p ^ j)) := fun j => ⟨by rw [pow_mul, ev]; exact (StrictBoundaryNorm.principalUnits₄ K).pow_mem ((StrictBoundaryNorm.principalUnits₄ K).pow_mem (x := v.1) v.2 M) _,
    by rw [sp, sz]; exact mul_pos (norm_pos_iff.2 (NeZero.ne _)) (norm_sub_pos_iff.2 (by simpa using U.ne))⟩
  obtain ⟨i, ei⟩ := (hv 0).exists_size; obtain ⟨j, ej⟩ := (cyc_gen K).exists_size
  have es : size (StrictBoundaryNorm.gen K ^ p ^ i) = size (recip U.γ ^ (M * p ^ j)) := by rw [sg, ← ei, ej, sp, sp]; simp [mul_right_comm]
  have := U.fin
  obtain ⟨m, hm⟩ := Vec.CoefficientExtension₂.exists_pow_mem p K (((isOpenMap_recip (K := K) _ ((isOpen_inertia (K := U.L)).preimage continuous_subtype_val)).preimage
    continuous_subtype_val).mem_nhds ⟨1, (inertia U.L).one_mem, map_one _⟩)
  obtain ⟨q, hq, scale⟩ := StrictBoundaryNorm.scale_pow p (NeZero.ne (M * p ^ j * p ^ m))
  refine ⟨q * c + q + 2, fun A _ T h => ?_⟩
  have T0 := norm_pos_iff.2 h.scale.unit.ne_zero
  have lt := fun {n} (l : n < q * c + q + 2) => pow_lt_pow_right_of_lt_one₀ T0 h.scale.lt l
  obtain ⟨V, inv, Vl⟩ := Fam.exists_inv h.scale T0
  obtain ⟨B, e, sc, eT, un, le⟩ := exists_gauge inv (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.scale.lt) T0 h.scale.lt
    (c := q * c + q + 2) (by omega) (X := (‖·‖ ≤ ‖T‖ ^ (q * c + q + 2))) h.prime ((StrictBoundaryNorm.big_ball _).mono fun _ k _ l => k _ (Fam.cancel Vl l))
  have := e.g.domain_nontrivial
  have un := fun u (h : u ∈ StrictBoundaryNorm.principalUnits₄ K) => un u (Pow.norm_of_sub_one h)
  have pr := le _ h.prime; rw [map_natCast] at pr
  obtain ⟨s1, e1⟩ := StrictBoundaryNorm.scale_of_close (y := (B.δ (recip U.γ) : B.R) - 1) sc
    (by simpa [eT, e.spec.eq, sub_sub] using (le _ (h.gen () ())).trans_lt (lt (n := 1) (by omega)))
  obtain ⟨s2, e2⟩ := scale s1 (by rw [e1, eT]; exact pr.trans (lt (by omega)).le)
  rw [pow_mul, ← Units.val_pow_eq_pow_val, ← map_pow] at s2 e2; rw [e1, eT] at e2
  have ker : ∀ d, Ker d → ‖(B.δ d : B.R) ^ p ^ m - 1‖ ≤ ‖T‖ ^ (q * c + q + 2) := fun d k => by
    obtain ⟨w, hw, (ew : recip w = d ^ p ^ m)⟩ := hm ⟨d, k.1⟩
    simpa [e.spec.eq, ew] using le _ (h.ker w hw (Units.ext (Subtype.ext ((cy hw).trans (by simp [ew, k.2])))) () ())
  obtain ⟨W, hW, a, b⟩ := root_scale hp (cyc_gen K) (hv j) es (un _ (cyc_gen K).mem) s2 e2 (by positivity) (lt (by omega)) pr ker
  constructor
  · have sm : ‖T‖ ^ (q * c + q + 2) ≤ (‖T‖ ^ q) ^ c := pow_mul ‖T‖ q c ▸ (lt (by omega)).le
    exact StrictBoundaryNorm.near_map (near_of_root hW b un (pr.trans sm) fun d k => (ker d k).trans sm) e.inv.hom.cont fun u _ => e.inv.eq u
  obtain ⟨r, r0, er⟩ : ∃ r > 0, r ^ p ^ (i + m) = ‖T‖ ^ q := ⟨_, Real.rpow_pos_of_pos (pow_pos T0 q) _, Real.rpow_inv_natCast_pow (pow_pos T0 q).le (NeZero.ne _)⟩
  refine HasCentre₂.map ⟨r, r0, (pow_lt_one_iff_of_nonneg r0.le (NeZero.ne _)).1 (er.trans_lt (e2 ▸ s2.lt)), ?_,
    grows_of (NeZero.pos _) r0 hW (a.trans er.ge) (by rwa [inv_pow, er])⟩ ?_ (map_tOf e.inv)
  · have := congrArg (centre p (‖((p ^ m : ℕ) : ℚ_[p])‖ * size (StrictBoundaryNorm.gen K ^ p ^ i))) er
    rw [StrictBoundaryNorm.centre_pow, StrictBoundaryNorm.centre_pow] at this
    refine (congrArg (centre p · r) ?_).trans (this.trans (congrArg (centre p · ‖T‖) ?_))
    · have := NeZero.ne (p : ℝ); simp [sg, pow_add]; field_simp
    · rw [Nat.cast_mul, norm_mul] at hq; rw [es, sp, ← sz]; linear_combination size (recip U.γ) * hq
  · simpa using (grows_scale sc (eT ▸ T0)).holder (k := 1) (by rw [e.left, Real.rpow_one, eT]; exact grows_scale h.scale T0)
      e.inv.hom.cont (eT ▸ T0) sc.lt zero_le_one

end ArtinSoluble.L.Blk.BlockBoundary

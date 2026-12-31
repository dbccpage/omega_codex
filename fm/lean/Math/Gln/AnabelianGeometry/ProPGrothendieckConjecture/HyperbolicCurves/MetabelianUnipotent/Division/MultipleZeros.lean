import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.UnramifiedParameter

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c) {f : X.Ω} {J : Subgroup X.Au}
def quotientRegularAtZeros (f : X.Ω) (a : M.A) : Prop := ∀ W : c.Y, X.ev W f = 0 → (W.1 ∉ c.Y0 → M.e W a = 0) ∧
  (W.1 ∈ c.Y0 → ∀ b x, a * x * M.j (c.τ 0 - X.c (X.ev W (c.τ 0))) = M.j f * b → M.e W b = 0)
theorem quotientRegularAtZeros_mul {a : M.A} (h : quotientRegularAtZeros M f a) (y : M.A) : quotientRegularAtZeros M f (a * y) := fun W e =>
  ⟨fun m => by rw [map_mul, (h W e).1 m, zero_mul], fun m b x q => (h W e).2 m b (y * x) (by rw [← q]; ring)⟩
include hp
theorem parameter_sub_const_mem_and_eval (z : Qb p) : c.τ 0 - X.c z ∈ c.Rb ∧ ∀ W : c.Y, X.ev W (c.τ 0 - X.c z) = X.ev W (c.τ 0) - z :=
  ⟨(boundedUnramifiedSubring₂ c ev_holds₂ hp).sub_mem (tau_mem_boundedUnramified ev_holds₂ hp 0) (const_mem_boundedUnramified ev_holds₂ hp z), fun W => by rw [place_ev_sub W.2.1 W.2.2.1 (c_mem_valuationSubring W.2.1 z), placeValue_const W.2.1]⟩
variable (h : f ∈ c.Rb)
include h
theorem quotientRegularAtZeros_sub_mul {a : M.A} (v : quotientRegularAtZeros M f a) (y : M.A) : quotientRegularAtZeros M f (a - M.j f * y) := fun W e =>
  ⟨fun m => by rw [map_sub, (v W e).1 m, map_mul, M.ej _ h, e]; simp, fun m b x q => by
    have := (v W e).2 m (b + y * x * M.j (c.τ 0 - X.c (X.ev W (c.τ 0)))) x (by linear_combination q)
    rw [map_add, map_mul, M.ej _ (parameter_sub_const_mem_and_eval hp _).1, (parameter_sub_const_mem_and_eval hp _).2] at this
    simpa using this⟩
variable (o : IsOpenUnramifiedOnChart J c) (f0 : f ≠ 0) (fx : ∀ s ∈ J, s f = f)
include o f0 fx
theorem dvd_mul_of_vanishing_at_poles {g : X.Ω} (gR : g ∈ c.Rb) (gx : ∀ s ∈ J, s g = g) {a : M.A} (ia : ∀ s : c.G, s.1 ∈ J → s • a = a)
    (ha : ∀ W : c.Y, g / f ∉ W.1 → M.e W a = 0 ∧ PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f) : M.j f ∣ a * M.j g := by
  have ev := ev_holds₂
  have gm := chart_maximumPrinciple_holds
  obtain ⟨Z, fz, hz⟩ := exists_finite_orbits_cover_zeros ev hp o f0
  obtain ⟨C, C0, hC⟩ := exists_fixed_bounded_with_values ev hp o (Z := {W ∈ Z | W ∈ c.Y ∧ g / f ∉ W}) (fz.subset fun _ h => h.1) fun _ h => h.2.1
  have same : ∀ g ∈ c.Rb, (∀ s ∈ J, s g = g) → ∀ W ∈ c.Y, ∀ s ∈ J, X.ev (s • W) g = X.ev W g := fun g a b W w s hs => by
    rw [← ev_smul_apply_of_fixes_c w.1 (mem_Fx_Cs_iff.1 (o.1 hs).2) (mem_valuationSubring_of_mem_chart_ring a w), b s hs]
  refine ((isClosed_setOf_chartElement_dvd ev gm hp M h f0).preimage (continuous_mul_const (M.j g))).closure_subset (Metric.mem_closure_iff.2 fun ε e0 => ?_)
  have d0 : 0 < ε / (C + 2) := by positivity
  obtain ⟨m, m1, m2, m3⟩ := exists_fixed_approx_of_fixed padicSimpson_w0 p X hp c M J o a ia _ d0
  obtain ⟨u, u1, u2, u3, u4⟩ := hC m m1 m2 _ d0.le fun W w => by
    have := (M.nm _ _).1 m3 ⟨W, w.2.1⟩
    rwa [map_sub, (ha ⟨W, w.2.1⟩ w.2.2).1, zero_sub, norm_neg, model_eval_map_eq_algebraMap_eval M m1, norm_algebraMap_padicComplex] at this
  have n1 : m - u ∈ c.Rb := (boundedUnramifiedSubring₂ c ev hp).sub_mem m1 u1
  have n2 : ∀ s ∈ J, s (m - u) = m - u := fun s hs => by rw [map_sub, m2 s hs, u2 s hs]
  have g2 : (m - u) * g / f ∈ c.Rb := mem_rb_of_forall_mem ev hp gm ((unramifiedSubfield c).div_mem ((unramifiedSubfield c).mul_mem n1.1 gR.1) h.1) fun W w => by
    by_cases z : g / f ∈ W
    · rw [mul_div_assoc]; exact mul_mem (mem_valuationSubring_of_mem_chart_ring n1 w) z
    obtain ⟨_, w', s, hs, rfl⟩ := hz W w (by_contra fun e => z (div_mem_and_ev_div w.1 (mem_valuationSubring_of_mem_chart_ring gR w) (mem_valuationSubring_of_mem_chart_ring h w) e).1)
    have y := smul_mem_Y_of_mem_G (o.1 hs).1 w
    have : X.ev W (m - u) = 0 := by
      rw [← same _ n1 n2 W w s hs, place_ev_sub y.1 (mem_valuationSubring_of_mem_chart_ring m1 y) (mem_valuationSubring_of_mem_chart_ring u1 y), u4 _ ⟨w', y, by rwa [← gx s hs, ← fx s hs, ← map_div₀, apply_mem_smul_valuationSubring_iff]⟩, sub_self]
    rw [mul_div_right_comm]
    exact mul_mem ((div_mem_iff_valuation_le f0).2 ((ha ⟨W, w⟩ z).2.2.2 _ n2 ((ev_eq_zero_iff_valuation_lt_one w.1 (mem_valuationSubring_of_mem_chart_ring n1 w)).1 this))) (mem_valuationSubring_of_mem_chart_ring gR w)
  refine ⟨M.j (m - u), ⟨_, by rw [← boundedUnramifiedMap_mul M h g2, mul_div_cancel₀ _ f0, boundedUnramifiedMap_mul M n1 gR]⟩, ?_⟩
  rw [dist_eq_norm, model_map_sub ev hp M m1 u1, ← sub_add]
  refine ((norm_add_le _ _).trans (add_le_add m3 ((norm_model_map_le_iff M u1).2 u3))).trans_lt ?_
  have : ε / (C + 2) * (C + 2) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith
theorem dvd_of_quotientRegularAtZeros_and_dvd_pow (u0 : ∀ W : c.Y, X.ev W f = 0 → W.1 ∉ c.Y0 → PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f) (u1 : ∀ W ∈ c.Y0, PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W (c.τ 0 - X.c (X.ev W (c.τ 0))))
    {a : M.A} (ia : ∀ s : c.G, s.1 ∈ J → s • a = a) : (quotientRegularAtZeros M f a → M.j f ∣ a) ∧ ((∀ W : c.Y, X.ev W f = 0 → M.e W a = 0) → ∃ n, M.j f ∣ a ^ n) := by
  classical
  have cn := fun {f} m n {x y} => mul_left_cancel_j_of_mem_rb ev_holds₂ (normOffFiniteFibres_of_hypothesis padicSimpson_w0) hp M (f := f) m n (x := x) (y := y)
  have sj : ∀ g ∈ c.Rb, (∀ s ∈ J, s g = g) → ∀ s : c.G, s.1 ∈ J → s • M.j g = M.j g := fun g m e s hs => by rw [smul_j_eq_j_apply M s m, e _ hs]
  let P : X.Ω → Prop := fun g => g ∈ c.Rb ∧ g ≠ 0 ∧ (∀ s ∈ J, s g = g) ∧ ∀ a : M.A, (∀ s : c.G, s.1 ∈ J → s • a = a) → (quotientRegularAtZeros M f a → M.j f ∣ a * M.j g → M.j f ∣ a) ∧
    ((∀ W : c.Y, X.ev W g = 0 → M.e W a = 0) → ∃ n, M.j g ∣ a ^ n)
  have P1 : P 1 := ⟨(boundedUnramifiedSubring₂ c ev_holds₂ hp).one_mem, one_ne_zero, fun s _ => map_one s, fun a _ => by simp [boundedUnramifiedMap_one]⟩
  have Pm : ∀ g g', P g → P g' → P (g * g') := fun g g' ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ => ⟨(boundedUnramifiedSubring₂ c ev_holds₂ hp).mul_mem a1 b1, mul_ne_zero a2 b2, fun s hs => by rw [map_mul, a3 s hs, b3 s hs], fun a i => by
    rw [boundedUnramifiedMap_mul M a1 b1]
    refine ⟨fun v d => (a4 a i).1 v ((b4 _ fun s hs => by rw [smul_mul', i s hs, sj g a1 a3 s hs]).1 (quotientRegularAtZeros_mul M v _) (by rwa [mul_assoc])), fun z => ?_⟩
    simp only [fun W : c.Y => place_ev_mul W.2.1 (mem_valuationSubring_of_mem_Rb a1 W) (mem_valuationSubring_of_mem_Rb b1 W), mul_eq_zero] at z
    obtain ⟨n, d⟩ := (a4 a i).2 fun W e => z W (.inl e)
    obtain ⟨n', d'⟩ := (b4 a i).2 fun W e => z W (.inr e)
    exact ⟨n + n', pow_add a n n' ▸ mul_dvd_mul d d'⟩⟩
  have Pu : ∀ V ∈ c.Y0, ∀ n, P ((c.τ 0 - X.c (X.ev V (c.τ 0))) ^ n) := fun V v n => by
    suffices P (c.τ 0 - X.c (X.ev V (c.τ 0))) by
      induction n with
      | zero => rwa [pow_zero]
      | succ n ih => rw [pow_succ]; exact Pm _ _ ih this
    obtain ⟨r1, r2⟩ := parameter_sub_const_mem_and_eval (c := c) hp (X.ev V (c.τ 0))
    have r0 := sub_const_ne_zero_of_transcendental₂ c.tr (X.ev V (c.τ 0))
    have y : ∀ W : c.Y, X.ev W (c.τ 0 - X.c (X.ev V (c.τ 0))) = 0 → W.1 ∈ c.Y0 ∧ X.ev V (c.τ 0) = X.ev W (c.τ 0) := fun W e =>
      have e := sub_eq_zero.1 ((r2 W).symm.trans e)
      ⟨⟨W.2.1, W.2.2.1, e ▸ v.2.2⟩, e.symm⟩
    have D := fun a i (z : ∀ W : c.Y, X.ev W (c.τ 0 - X.c (X.ev V (c.τ 0))) = 0 → M.e W a = 0) =>
      (dv_holds p X hp c M J o _ r1 r0 (u1 V v).1).2 a i fun W e => ⟨z W e, (y W e).2 ▸ u1 W (y W e).1⟩
    refine ⟨r1, r0, (u1 V v).1, fun a i => ⟨fun w ⟨b, e⟩ => ?_, fun z => ⟨1, by simpa using D a i z⟩⟩⟩
    obtain ⟨b', rfl⟩ := D b (fun s hs => cn h f0 (by rw [← e, ← sj f h fx s hs, ← smul_mul', ← e, smul_mul', i s hs, sj _ r1 (u1 V v).1 s hs])) fun W q => by
      by_cases z : X.ev W f = 0
      · exact (w W z).2 (y W q).1 b 1 (by rw [mul_one, ← (y W q).2, e])
      have := congrArg (M.e W) e
      rw [map_mul, map_mul, M.ej _ r1, M.ej _ h, q, coe_Qb_eq_algebraMap, coe_Qb_eq_algebraMap, map_zero, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left ((map_ne_zero _).2 z)
    exact ⟨b', cn r1 r0 (by linear_combination e)⟩
  have ar : ∀ V ∈ c.Y0, ∃ n : ℕ, (c.τ 0 - X.c (X.ev V (c.τ 0))) ^ n / f ∈ V := fun V v => by
    have l := valuation_sub_placeValue_lt_one v.1 v.2.1
    obtain ⟨N, N0, q⟩ := ab_val (T := c.τ 0 - X.c (X.ev V (c.τ 0))) (fun a => c.tr (by simpa [c_eq_algebraMap₂] using a.add (isAlgebraic_algebraMap (X.ev V (c.τ 0))))) f0
    obtain ⟨k, q⟩ := q V ⟨v.1, (mem_and_ev_eq_iff_valuation_sub_c_lt_one v.1).2 (by simpa using l)⟩
    refine ⟨k.toNat, (div_mem_iff_valuation_le f0).2 ?_⟩
    rw [map_pow, ← zpow_natCast]
    exact ((zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (by simpa using sub_const_ne_zero_of_transcendental₂ c.tr _)) l.le (Int.self_le_toNat k)).trans q.ge).trans
      (pow_le_of_le_one zero_le ((V.valuation_le_one_iff _).2 (mem_valuationSubring_of_mem_chart_ring h (Y0_subset_Y v))) N0)
  choose! n hn using ar
  obtain ⟨Z, fz, hz⟩ := exists_finite_orbits_cover_zeros ev_holds₂ hp o f0
  obtain ⟨g, ⟨g1, g0, g2, g3⟩, hg⟩ : ∃ g, P g ∧ ∀ W ∈ c.Y, g / f ∉ W → X.ev W f = 0 ∧ W ∉ c.Y0 := by
    have Pp := fun S : Finset X.ValuationRings => Finset.prod_induction (s := S) (fun V => (c.τ 0 - X.c (X.ev V (c.τ 0))) ^ n V) P Pm P1
    have Pg := Pp (fz.inter_of_left c.Y0).toFinset fun V v => Pu V ((Set.Finite.mem_toFinset _).1 v).2 _
    refine ⟨_, Pg, fun W w z => ?_⟩
    have e : X.ev W f = 0 := by_contra fun e => z (div_mem_and_ev_div w.1 (mem_valuationSubring_of_mem_chart_ring Pg.1 w) (mem_valuationSubring_of_mem_chart_ring h w) e).1
    refine ⟨e, fun m => z ?_⟩
    obtain ⟨_, w', s, hs, rfl⟩ := hz W w e
    have y := smul_mem_Y0_of_mem_G (o.1 hs).1 m
    rw [← apply_mem_smul_valuationSubring_iff (s := s), map_div₀, fx s hs, Pg.2.2.1 s hs, ← Finset.mul_prod_erase _ _ ((fz.inter_of_left c.Y0).mem_toFinset.2 ⟨w', y⟩), mul_div_right_comm]
    exact mul_mem (hn _ y) (mem_valuationSubring_of_mem_chart_ring (Pp _ fun V v => Pu V ((Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_erase v)).2 _).1 (Y0_subset_Y y))
  have st := fun z : ∀ W : c.Y, X.ev W f = 0 → W.1 ∉ c.Y0 → M.e W a = 0 => dvd_mul_of_vanishing_at_poles hp M h o f0 fx g1 g2 ia fun W q => ⟨z W (hg W W.2 q).1 (hg W W.2 q).2, u0 W (hg W W.2 q).1 (hg W W.2 q).2⟩
  refine ⟨fun v => (g3 a ia).1 v (st fun W e => (v W e).1), fun z => ?_⟩
  obtain ⟨Z', fz', hz'⟩ := exists_finite_orbits_cover_zeros ev_holds₂ hp o g0
  let S := fz'.toFinset.filter (X.ev · f ≠ 0)
  obtain ⟨N, d⟩ := (g3 (a * ∏ V ∈ S, (M.k (X.ev V f) - M.j f)) fun s hs => by
    simp only [smul_mul', Finset.smul_prod', smul_sub, ia s hs, sj f h fx s hs, smul_k_eq_of_mem_fx_Cs M (o.1 hs).2]).2 fun W e => by
      rw [map_mul, map_prod]
      by_cases q : X.ev W f = 0
      · rw [z W q, zero_mul]
      obtain ⟨_, w', s, hs, rfl⟩ := hz' W W.2 e
      have r : X.ev (s • W.1) f = X.ev W f := by rw [← ev_smul_apply_of_fixes_c W.2.1 (mem_Fx_Cs_iff.1 (o.1 hs).2) (mem_valuationSubring_of_mem_Rb h W), fx s hs]
      rw [Finset.prod_eq_zero (i := s • W.1) (by simpa [S, r, q] using w') (by rw [map_sub, M.ek, M.ej _ h, r, sub_self]), mul_zero]
  have d' := (st fun W e _ => z W e).trans (mul_dvd_mul_left a d)
  rw [mul_pow, ← mul_assoc, ← pow_succ'] at d'
  refine ⟨_, (IsCoprime.pow_right (IsCoprime.prod_right fun V v => ?_)).dvd_of_dvd_mul_right d'⟩
  have : (X.ev V f : ℂ_[p]) ≠ 0 := by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 (Finset.mem_filter.1 v).2
  exact ⟨M.k (X.ev V f : ℂ_[p])⁻¹, M.k (X.ev V f : ℂ_[p])⁻¹, by rw [← mul_add, add_sub_cancel, ← map_mul, inv_mul_cancel₀ this, map_one]⟩
end ProPGrothendieck.HyperbolicCurves

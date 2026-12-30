import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PairsNearIdentity.IsolatedZeros

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology Metric
open scoped Pointwise
section
variable {K : Type} [NontriviallyNormedField K]
theorem analyticAt_hasDerivAt_of_eventually_hasSum {a : ℕ → K} {f : K → K} {x : K} (h : ∀ᶠ t in 𝓝 0, HasSum (fun n => a n * t ^ n) (f (x + t))) : AnalyticAt K f x ∧ HasDerivAt f (a 1) x := by
  have s : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars K a) x := hasFPowerSeriesAt_iff.2 (h.mono fun t o => by simpa [mul_comm] using o)
  exact ⟨s.analyticAt, by simpa using s.hasDerivAt⟩
theorem exists_analyticAt_eq_pow_mul_of_hasSum {a : ℕ → K} {f : K → K} (h : ∀ᶠ t in 𝓝 0, HasSum (fun n => a n * t ^ n) (f t)) {μ : ℕ} (z : ∀ j < μ, a j = 0) :
    ∃ u, AnalyticAt K u 0 ∧ u 0 = a μ ∧ ∀ᶠ t in 𝓝 0, f t = t ^ μ * u t := by
  classical
  have k : ∀ᶠ t in 𝓝 0, HasSum (fun n => a (n + μ) * t ^ n) (if t = 0 then a μ else f t / t ^ μ) ∧ f t = t ^ μ * if t = 0 then a μ else f t / t ^ μ := h.mono fun t o => by
    have s := (hasSum_nat_add_iff' μ).2 o
    rw [Finset.sum_eq_zero fun j m => by rw [z j (Finset.mem_range.1 m), zero_mul], sub_zero] at s
    have q : HasSum (fun n => a (n + μ) * t ^ n) (if t = 0 then a μ else f t / t ^ μ) := by
      split_ifs with t0
      · simpa using hasSum_single (f := fun n => a (n + μ) * t ^ n) 0 fun n m => by simp [t0, m]
      · exact (s.div_const (t ^ μ)).congr_fun fun n => by rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ t0)]
    exact ⟨q, s.unique ((q.mul_left (t ^ μ)).congr_fun fun n => by ring)⟩
  exact ⟨fun t => if t = 0 then a μ else f t / t ^ μ, (analyticAt_hasDerivAt_of_eventually_hasSum (k.mono fun t o => by rw [zero_add]; exact o.1)).1, if_pos rfl, k.mono fun _ o => o.2⟩
theorem exists_roots_pow_mul_add_hasDerivAt_ne_zero [CompleteSpace K] [IsAlgClosed K] [CharZero K] {u w : K → K} (hu : AnalyticAt K u 0) (hw : AnalyticAt K w 0) (u0 : u 0 ≠ 0) (w0 : w 0 ≠ 0) (m ν : ℕ) {P : K → Prop} (hP : ∀ᶠ t in 𝓝 0, P t) :
    ∀ᶠ c in 𝓝 0, c ≠ 0 → ∃ T : Fin (m + 1) → K, T.Injective ∧ ∀ i, T i ≠ 0 ∧ P (T i) ∧ T i ^ (m + 1) * u (T i) + c * w (T i) = 0 ∧
      ∃ D ≠ 0, HasDerivAt (fun t => t ^ ν * (t ^ (m + 1) * u t + c * w t)) D (T i) := by
  have m0 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (-u 0 / w 0) m.succ_pos
  have β0 : β ≠ 0 := fun o => div_ne_zero (neg_ne_zero.2 u0) w0 (by rw [← hβ, o, zero_pow m.succ_ne_zero])
  have d1 := hasStrictDerivAt_pow (m + 1) β
  have n1 := mul_ne_zero m0 (pow_ne_zero (m + 1 - 1) β0)
  obtain ⟨r, r', r0, r1, r2⟩ : ∃ r : K → K, ∃ r', r (-u 0 / w 0) = β ∧ HasStrictDerivAt r r' (-u 0 / w 0) ∧ ∀ᶠ y in 𝓝 (-u 0 / w 0), r y ^ (m + 1) = y :=
    hβ ▸ ⟨d1.localInverse _ _ _ n1, _, (d1.hasStrictFDerivAt_equiv n1).localInverse_apply_image, d1.to_localInverse n1, (d1.hasStrictFDerivAt_equiv n1).eventually_right_inverse⟩
  have hh : AnalyticAt K (fun t => -u t / w t) 0 := hu.neg.div hw w0
  have d2 : HasStrictDerivAt (fun t => t * r (-u t / w t)) β 0 := by
    simpa [r0] using (hasStrictDerivAt_id (0 : K)).fun_mul (HasStrictDerivAt.comp (h := fun t => -u t / w t) 0 r1 hh.hasStrictDerivAt)
  have c1 : ContinuousAt (fun t => ((m + 1 : ℕ) : K) * u t * w t + t * (deriv u t * w t - u t * deriv w t)) 0 :=
    ((continuousAt_const.mul hu.continuousAt).mul hw.continuousAt).add (continuousAt_id.mul ((hu.deriv.continuousAt.mul hw.continuousAt).sub (hu.continuousAt.mul hw.deriv.continuousAt)))
  have ev := hP.and ((hh.continuousAt.eventually r2).and ((hw.continuousAt.eventually_ne w0).and (hu.eventually_analyticAt.and (hw.eventually_analyticAt.and
    (c1.eventually_ne (y := 0) (by rw [zero_mul, add_zero]; exact mul_ne_zero (mul_ne_zero m0 u0) w0))))))
  have im := image_mem_map (m := fun t => t * r (-u t / w t)) ev
  rw [d2.map_nhds_eq β0, zero_mul] at im
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 im
  have : NeZero ((m + 1 : ℕ) : K) := ⟨m0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (m + 1)
  filter_upwards [ball_mem_nhds (0 : K) (pow_pos ε0 (m + 1))] with c n c0
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq c m.succ_pos
  have α0 : α ≠ 0 := fun o => c0 (by rw [← hα, o, zero_pow m.succ_ne_zero])
  have x1 (i : Fin (m + 1)) : (ζ ^ i.1 * α) ^ (m + 1) = c := by rw [mul_pow, ← pow_mul, mul_comm i.1, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hα]
  choose T h1 h2 using fun i : Fin (m + 1) => hε (a := ζ ^ i.1 * α) (mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ (m + 1) ε0.le (by rw [← norm_pow, x1]; exact mem_ball_zero_iff.1 n)))
  refine ⟨T, fun i j o => Fin.ext (hζ.pow_inj i.2 j.2 (mul_right_cancel₀ α0 ((h2 i).symm.trans (o ▸ h2 j)))), fun i => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 i
  have e1 := x1 i
  rw [← h2 i] at e1
  beta_reduce at e1
  rw [mul_pow, a2] at e1
  have t0 : T i ≠ 0 := fun o => c0 (by rw [← e1, o, zero_pow m.succ_ne_zero, zero_mul])
  have e2 : T i ^ (m + 1) * u (T i) + c * w (T i) = 0 := by rw [← e1]; field_simp; ring
  refine ⟨t0, a1, e2, _, fun o => ?_, (hasDerivAt_pow ν _).fun_mul (((hasDerivAt_pow (m + 1) _).fun_mul a4.differentiableAt.hasDerivAt).fun_add (a5.differentiableAt.hasDerivAt.const_mul c))⟩
  rw [e2, mul_zero, zero_add, Nat.add_sub_cancel] at o
  refine mul_ne_zero (pow_ne_zero m t0) a6 ?_
  linear_combination w (T i) * (mul_eq_zero.1 o).resolve_left (pow_ne_zero ν t0) - deriv w (T i) * e2
end
variable {p : ℕ} [Fact p.Prime] {φ ψ : ℕ → ℂ_[p]} {R : ℝ} {z : ℂ_[p]}
theorem formCoeff_add_smul (h : CurvesOverTowers.Bd φ R) (k : CurvesOverTowers.Bd ψ R) (n : ‖z‖ ≤ R) (r0 : 0 < R) (c : ℂ_[p]) (j : ℕ) : dv (φ + c • ψ) z j = dv φ z j + c * dv ψ z j := by
  rw [dv_eq_raK_mul_succ, dv_eq_raK_mul_succ, dv_eq_raK_mul_succ, taylorCoeff_add_smul k h n r0]; ring
theorem eventually_hasSum_formCoeff (h : CurvesOverTowers.Bd φ R) (n : ‖z‖ ≤ R) (r0 : 0 < R) : ∀ᶠ t in 𝓝 0, HasSum (fun n => dv φ z n * t ^ n) (dv φ (z + t) 0) :=
  eventually_of_mem (closedBall_mem_nhds 0 r0) fun _ o => hasSum_derivCoeff_mul_pow h r0 n (mem_closedBall_zero_iff.1 o)
theorem exists_injective_simple_zeros_perturbation (h : CurvesOverTowers.Bd φ R) (k : CurvesOverTowers.Bd ψ R) (n : ‖z‖ ≤ R) (r0 : 0 < R) {ν m : ℕ} (a : ∀ j < ν + (m + 1), dv φ z j = 0) (a' : dv φ z (ν + (m + 1)) ≠ 0) (b : ∀ j < ν, dv ψ z j = 0) (b' : dv ψ z ν ≠ 0) :
    ∀ᶠ c in 𝓝 (0 : ℂ_[p]), c ≠ 0 → ∃ y : Fin (m + 1) → ℂ_[p], y.Injective ∧ ∀ i, y i ≠ z ∧ ‖y i‖ ≤ R ∧ dv (φ + c • ψ) (y i) 0 = 0 ∧ dv (φ + c • ψ) (y i) 1 ≠ 0 := by
  obtain ⟨u, u1, u2, u3⟩ := exists_analyticAt_eq_pow_mul_of_hasSum (eventually_hasSum_formCoeff h n r0) a
  obtain ⟨w, w1, w2, w3⟩ := exists_analyticAt_eq_pow_mul_of_hasSum (eventually_hasSum_formCoeff k n r0) b
  filter_upwards [exists_roots_pow_mul_add_hasDerivAt_ne_zero u1 w1 (u2 ▸ a') (w2 ▸ b') m ν ((eventually_of_mem (closedBall_mem_nhds (0 : ℂ_[p]) r0) fun _ o => mem_closedBall_zero_iff.1 o).and (u3.and w3).eventually_nhds)] with c H c0
  obtain ⟨T, i, H⟩ := H c0
  refine ⟨fun j => z + T j, fun _ _ o => i (add_left_cancel o), fun j => ?_⟩
  obtain ⟨t0, ⟨nt, ev⟩, e, D, D0, hD⟩ := H j
  have ny := norm_add_le_of_norm_le_ultrametric₂ n nt
  refine ⟨by simpa using t0, ny, ?_, ?_⟩ <;> rw [formCoeff_add_smul h k ny r0]
  · rw [ev.self_of_nhds.1, ev.self_of_nhds.2]
    linear_combination T j ^ ν * e
  · have := (((analyticAt_hasDerivAt_of_eventually_hasSum (f := fun y => dv φ y 0) (eventually_hasSum_formCoeff h ny r0)).2.comp_const_add z (T j)).fun_add (((analyticAt_hasDerivAt_of_eventually_hasSum (f := fun y => dv ψ y 0) (eventually_hasSum_formCoeff k ny r0)).2.comp_const_add z (T j)).const_mul c)).unique
      (hD.congr_of_eventuallyEq (ev.mono fun s o => by beta_reduce; rw [o.1, o.2]; ring))
    rwa [this]
variable {X : ClosedCurveField p} {A : CurveWithCusps X} {e : X.Au → ℤ_[p]} {d : SheetWithZero 2 X}
theorem exists_small_sheet_about_point (p2 : p ≠ 2) (h : IsPointOnSheet A d) (lo : IsFormSeriesOnSheet A e d φ) {y : ℂ_[p]} (n : ‖y‖ ≤ ‖d.ρ‖) {r : Qb p} (r0 : r ≠ 0) (r1 : ‖r‖ ≤ ‖d.ρ‖) :
    ∃ d₁ : SheetWithZero 2 X, IsPointOnSheet A d₁ ∧ IsFormSeriesOnSheet A e d₁ d₁.φ ∧ dv d₁.φ d₁.z = dv φ y ∧ d₁.P ⊆ d.P ∧ (y = d.z → LiesOverPoint₃ A d d₁) ∧ ∀ W ∈ d₁.P, ‖(X.ev W (d.τ 1) : ℂ_[p]) - y‖ ≤ ‖r‖ := by
  have c := h.2.2.2.2.1
  have sh := lo.2.1
  have ⟨ht, hJ, v0, sh', _⟩ := sh
  have le := l1_le hJ
  have p1 := one_lt_prime_real₃ (p := p)
  have σ0 : (p : Qb p) ^ 2 * r ≠ 0 := mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) r0
  have s0 := norm_pos_iff.2 σ0
  have s2 : p * ‖(p : Qb p) ^ 2 * r‖ ≤ ‖r‖ := by
    rw [norm_mul, norm_pow, norm_prime_padicAlgClosure, sq, mul_assoc, mul_inv_cancel_left₀ (by positivity)]; exact mul_le_of_le_one_left (norm_nonneg _) inv_prime_lt_one_real.le
  have s1 : ‖(p : Qb p) ^ 2 * r‖ ≤ ‖r‖ := le_trans (by nlinarith) s2
  obtain ⟨a, ha⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt (y - ((p ^ 2 * r : Qb p) : ℂ_[p])) s0
  rw [dist_eq_norm, sub_right_comm, ← coe_Qb_eq_algebraMap] at ha
  have ns : ‖((p ^ 2 * r : Qb p) : ℂ_[p])‖ = ‖(p : Qb p) ^ 2 * r‖ := UniformSpace.Completion.norm_coe _
  have z0 : y - a ≠ 0 := fun o => by rw [o, zero_sub, norm_neg, ns] at ha; exact ha.false
  have z1 : ‖y - a‖ ≤ ‖(p : Qb p) ^ 2 * r‖ := sub_add_cancel (y - a) _ ▸ norm_add_le_of_norm_le_ultrametric₂ ha.le ns.le
  have aa : ‖a‖ ≤ ‖d.ρ‖ := by
    rw [← norm_algebraMap' ℂ_[p] a, ← coe_Qb_eq_algebraMap, ← sub_sub_cancel y a]; exact ultrametric_norm_sub_le₂ n ((z1.trans s1).trans r1)
  obtain ⟨V, v1, v2⟩ := (sh'.2.2.2.1 a (by rwa [v0, mem_closedBall_zero_iff])).2.1
  have S := Sh_recenter sh' v1 r0 r1
  have Q1 W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1 - X.c a) V r d.b) := ((S.2 W).1 (sheetPlaces_sub_const v1.1.1 v1.1.2.1 ▸ w)).1
  have al : A.AllClassesExpandOnSheet (d.τ 1 - X.c a) V (p ^ 2 * r) d.b := allClassesExpand_of_sheet p2 ⟨transcendental_sub_const ht, fun g m => mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 (fixing_insert_sub_const.ge (le m))).1, by rw [ev_sub_const v1.1.1 v1.1.2.1, v2, sub_self], Sh_sub_c S.1 a,
    fun W w o => (not_mem_C_of_mem_Sp sh c (Q1 W w) o).elim⟩
  have Q2 W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1 - X.c a) V (p ^ 2 * r) d.b) := Q1 W ((Sh_and_Sp_subset_of_norm_le (Sh_sub_c S.1 a) σ0 s1).2 w)
  have l := (localExpansion_indicator_at_new_centre p2 lo (curveWithCusps_le_self A) al.1 Q2 (s2.trans r1)).2
  have k := changeCentre_key p2 lo (curveWithCusps_le_self A) l Q2 z1
  rw [sub_add_cancel] at k
  rw [Set.indicator_eq_self.2 fun s m => not_not.1 fun o => m (lo.2.2.1.2.1 s o)] at l
  obtain ⟨τ, t1, t0, t2⟩ := exists_compatible_roots_all_orders (d.τ 1 - X.c a)
  refine ⟨⟨τ, d.b, V, p ^ 2 * r, 0, 0, lfK φ a, y - a⟩, ?_⟩
  simp only [IsPointOnSheet, IsFormSeriesOnSheet, LiesOverPoint₃, SheetWithZero.P, t1]
  refine ⟨⟨t2, t0, trivial, trivial, not_mem_C_of_mem_Sp sh c v1, al, z1, z0⟩, l, k, Q2, fun o => ⟨1, one_mem _, a, rfl, by rw [one_smul]; exact Q2, (sub_add_cancel _ _).trans o⟩, fun W w => ?_⟩
  have := norm_ev_le_of_mem_sheet al.1 w
  rw [ev_sub_const w.1.1 (Q2 W w).1.2.1, coe_Qb_eq_algebraMap (_ - _), map_sub, ← coe_Qb_eq_algebraMap, ← coe_Qb_eq_algebraMap] at this
  rw [← sub_sub_sub_cancel_right _ y (a : ℂ_[p])]
  exact (ultrametric_norm_sub_le₂ this z1).trans s1
theorem exists_nonconjugate_sheets_of_distinct_zeros (p2 : p ≠ 2) (h : IsPointOnSheet A d) (lo : IsFormSeriesOnSheet A e d φ) {k : ℕ} {y : Fin k → ℂ_[p]} (i : y.Injective) {μ : Fin k → ℕ} (n : ∀ i, ‖y i‖ ≤ ‖d.ρ‖ ∧ μ i ≠ 0 ∧ (∀ j < μ i, dv φ (y i) j = 0) ∧ dv φ (y i) (μ i) ≠ 0) :
    ∃ d₁ : Fin k → SheetWithZero 2 X, HasZerosOfExactOrders A e d₁ μ ∧ ∀ i, (d₁ i).P ⊆ d.P ∧ (y i = d.z → LiesOverPoint₃ A d (d₁ i)) := by
  have t : Tendsto (fun r : Qb p => ‖r‖) (𝓝[≠] 0) (𝓝 0) := tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ r : Qb p in 𝓝[≠] 0, ∀ a b, a ≠ b → ‖r‖ < ‖y a - y b‖ := eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun o =>
    t.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 (i.ne o)))
  obtain ⟨r, r0, r1, r2⟩ := (eventually_mem_nhdsWithin.and ((t.eventually_lt_const (norm_pos_iff.2 lo.2.1.2.2.2.1.1)).and ev)).exists
  choose d₁ a1 a2 a3 a4 a5 a6 using fun a => exists_small_sheet_about_point p2 h lo (n a).1 r0 r1.le
  refine ⟨d₁, fun a => ⟨⟨a1 a, a2 a, (n a).2.1, (Vo_iff_forall_dv_eq_zero p2 (a2 a)).2 (a3 a ▸ (n a).2.2.1), fun q => (n a).2.2.2 (a3 a ▸ q _ (a2 a) _ (Nat.lt_succ_self _))⟩, fun b s m W w w' => ?_⟩, fun a => ⟨a4 a, a5 a⟩⟩
  have u : X.ev (s • W) (d.τ 1) = X.ev W (d.τ 1) := (smul_mem_PP_of_mem_Fx_insert_Cs (Z := {X.ev W (d.τ 1)}) (l1_le lo.2.1.2.1 m) ⟨(a4 a w).1.1, (a4 a w).1.2.1, rfl⟩).2.2
  have := ultrametric_norm_sub_le₂ (u ▸ a6 b _ w') (a6 a _ w)
  rw [sub_sub_sub_cancel_left] at this
  by_contra o
  exact (r2 a b o).not_ge this
theorem zeroSplits_aux : ZeroSplits := by
  intro p _ X p2 A e b d μ ν h _ l v nv
  obtain ⟨a0, a1⟩ := dv_eq_zero_and_ne_zero_of_Zm p2 h
  obtain ⟨pn, L, m0, -⟩ : IsPointOnSheet A d ∧ IsFormSeriesOnSheet A e d d.φ ∧ μ ≠ 0 ∧ _ := (h 0).1
  obtain ⟨ψ, M⟩ : ∃ ψ, IsFormSeriesOnSheet A b d ψ := by
    by_contra o
    exact nv fun ψ M => (o ⟨ψ, M⟩).elim
  have b0 := v ψ M
  have b1 : dv ψ d.z ν ≠ 0 := fun q => nv ((Vo_iff_forall_dv_eq_zero p2 M).2 fun j k => (Nat.lt_succ_iff_lt_or_eq.1 k).elim (b0 j) fun o => o ▸ q)
  have nz := pn.2.2.2.2.2.2.1
  have r0 := (norm_pos_iff.2 pn.2.2.2.2.2.2.2).trans_le nz
  have La (a : ℤ_[p]) : IsFormSeriesOnSheet A (e + a • b) d (d.φ + zC p a • ψ) := by simpa [IsFormSeriesOnSheet] using l2_add p2 L M a
  have dl := formCoeff_add_smul L.1 M.1 nz r0
  have lw (c) : ∀ j < ν, dv (d.φ + c • ψ) d.z j = 0 := fun j k => by rw [dl, a0 j (k.trans_le l), b0 j k, mul_zero, add_zero]
  have tz : Tendsto (zC p) (𝓝[≠] 0) (𝓝 0) := tendsto_zC_zero.mono_left nhdsWithin_le_nhds
  obtain rfl | l' := l.eq_or_lt
  · filter_upwards [((tz.mul_const (dv ψ d.z ν)).const_add (dv d.φ d.z ν)).eventually_ne (b₂ := 0) (by rwa [zero_mul, add_zero])] with a o
    obtain ⟨d₁, x1, x2⟩ := exists_nonconjugate_sheets_of_distinct_zeros p2 pn (La a) (y := fun _ : Fin 1 => d.z) (fun _ _ _ => Subsingleton.elim _ _) (μ := fun _ => ν) fun _ => ⟨nz, m0, lw _, by rwa [dl]⟩
    exact ⟨1, d₁, _, x1, by simp, fun i => ⟨(x2 i).1, .inr ⟨rfl, (x2 i).2 rfl⟩⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l'
  filter_upwards [tz.eventually (exists_injective_simple_zeros_perturbation L.1 M.1 nz r0 (ν := ν) (m := m) a0 a1 b0 b1), eventually_mem_nhdsWithin] with a H a2
  have c0 : zC p a ≠ 0 := fun o => a2 (PadicInt.coe_eq_zero.1 ((algebraMap ℚ_[p] ℂ_[p]).injective (o.trans (map_zero _).symm)))
  obtain ⟨y, i, H⟩ := H c0
  have hy (j) : ‖y j‖ ≤ ‖d.ρ‖ ∧ 1 ≠ 0 ∧ (∀ s < 1, dv (d.φ + zC p a • ψ) (y j) s = 0) ∧ dv (d.φ + zC p a • ψ) (y j) 1 ≠ 0 :=
    ⟨(H j).2.1, one_ne_zero, fun s k => Nat.lt_one_iff.1 k ▸ (H j).2.2.1, (H j).2.2.2⟩
  by_cases n0 : ν = 0
  · obtain ⟨d₁, x1, x2⟩ := exists_nonconjugate_sheets_of_distinct_zeros p2 pn (La a) i (μ := fun _ => 1) hy
    exact ⟨_, d₁, _, x1, by simp [n0], fun i => ⟨(x2 i).1, .inl rfl⟩⟩
  obtain ⟨d₁, x1, x2⟩ := exists_nonconjugate_sheets_of_distinct_zeros p2 pn (La a) (y := Fin.cons d.z y) (Fin.cons_injective_iff.2 ⟨fun ⟨j, o⟩ => (H j).1 o, i⟩) (μ := Fin.cons ν fun _ => 1)
    (Fin.cases ⟨nz, n0, lw _, show dv _ d.z ν ≠ 0 by rw [dl, a0 ν l', zero_add]; exact mul_ne_zero c0 b1⟩ hy)
  exact ⟨_, d₁, _, x1, by rw [Fin.sum_cons]; simp [add_assoc], fun i => ⟨(x2 i).1, Fin.cases (.inr ⟨rfl, (x2 0).2 rfl⟩) (fun _ => .inl rfl) i⟩⟩
theorem zeroSplits_holds : ZeroSplits := zeroSplits_aux
end ProPGrothendieck.CurvesOverTowers

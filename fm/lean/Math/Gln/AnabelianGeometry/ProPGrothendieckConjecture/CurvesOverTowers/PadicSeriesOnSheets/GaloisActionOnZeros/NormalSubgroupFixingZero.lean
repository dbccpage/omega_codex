import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CompatiblePairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.Conjugacy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.SheetCentre.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Construction

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology NormedSpace Metric
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {t b : X.Ω} {V W : X.ValuationRings} {ρ : Qb p} {e : X.Au → ℤ_[p]} {φ φ' : ℕ → ℂ_[p]} {R : ℝ} {z : ℂ_[p]}
theorem norm_lt_prime_mul_of_norm_le (r : 0 < R) (n : ‖z‖ ≤ R) : ‖z‖ < p * R := n.trans_lt (lt_mul_of_one_lt_left r one_lt_prime_real₃)
theorem coeffBound_theta_of_pos (r : 0 < R) (h : CurvesOverTowers.Bd φ R) : CurvesOverTowers.Bd (CurvesOverTowers.th φ) R := hnB_hnT (norm_lt_prime_mul_of_norm_le (p := p) (z := 0) r (by simpa using r.le) |>.trans_le' (norm_nonneg _)) h
theorem mul_dv_zero_eq_ser_th (r : 0 < R) (h : CurvesOverTowers.Bd φ R) (n : ‖z‖ ≤ R) : z * dv φ z 0 = ser (CurvesOverTowers.th φ) z := by
  rw [ser.eq_1 (CurvesOverTowers.th φ), (summable_coeff_mul_pow_of_bound (coeffBound_theta_of_pos r h) n).tsum_eq_zero_add, dv, ser, ← tsum_mul_left]
  simp only [CurvesOverTowers.th, Nat.cast_zero, zero_mul, zero_add, add_zero, one_mul, Nat.choose_one_right]
  exact tsum_congr fun k => by ring
theorem galois_smul_series_theta (r : 0 < R) (h : CurvesOverTowers.Bd φ R) (n : ‖z‖ ≤ R) (σ : padicAbsGaloisGroup p) : σ • ser (CurvesOverTowers.th φ) z = ser (CurvesOverTowers.th fun k => σ • φ k) (σ • z) :=
  (l2_act σ (coeffBound_theta_of_pos r h) n).trans (congrArg (ser · _) (funext fun k => (padicComplex_galois_smul_mul₂ σ _ _).trans (congrArg (· * _) (map_natCast (galoisExtendCompletion σ) k))))
theorem exists_algebraic_of_eventually_nhds (z : ℂ_[p]) {P : ℂ_[p] → Prop} (h : ∀ᶠ y in 𝓝 z, P y) : ∃ a : Qb p, P a := (UniformSpace.Completion.denseRange_coe.mem_nhds h :)
variable (hp : p ≠ 2)
include hp
theorem series_ev_eq_of_norm_sub_exp_le (h : A.Lo t V ρ b e 0 φ) {ψ : X.ValuationRings → ℂ_[p]} (s' : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖ψ W‖ ≤ (p : ℝ)⁻¹) (h' : ∀ m, ∃ y f : X.Ω, y ^ p ^ m = f ∧ X.ev V f = 1 ∧ (∀ s ∈ A.J, s y = X.c (X.ζ m) ^ (e s).appr m * y) ∧
    ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, f ∈ W ∧ ‖(X.ev W f : ℂ_[p]) - exp (ψ W)‖ * p ^ (m + 1) ≤ 1) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) (n : ‖X.ev W t‖ ≤ (p : ℝ)⁻¹ * ‖ρ‖) : ser φ (X.ev W t) = ψ W := by
  have E := ex_holds₂ p ℂ_[p] hp norm_one.le
  have s W w := norm_ser_le_inv_of_bound h.1 (norm_ev_le_of_mem_sheet (W := W) h.2.1 w)
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (l2_q1 (p := p)))) fun m => ?_))
  obtain ⟨y, f, q, o, ei, u⟩ := h.2.2.2 m
  obtain ⟨y', f', q', o', ei', u'⟩ := h' m
  have ⟨ht, hJ, v0, sh, _⟩ := h.2.1
  have a W w := l2_ne hp (s W w) (u W w).2
  have a' W w := l2_ne hp (s' W w) (u' W w).2
  have n0 W w : X.ev W f ≠ 0 := fun z => by simpa [z] using (a W w).2.1
  have n1 W w : X.ev W f' ≠ 0 := fun z => by simpa [z] using (a' W w).2.1
  have d : (y / y') ^ p ^ m = f / f' := by
    rw [div_pow, q, q']; simp [l1_ap]
  obtain ⟨-, k⟩ := l1_cmp hp ht (l1_le hJ) (l1_cs A).2 sh (NeZero.ne (p ^ m)) (w := y / y') (fun s j => by
    rw [map_div₀, ei s j, ei' s j, mul_div_mul_left _ _ (pow_ne_zero _ ((map_ne_zero _).2 ((X.ep m).1.ne_zero (NeZero.ne _))))]) fun W w => by
    rw [d, map_div₀, (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).2 ⟨(u W w).1, n0 W w⟩, (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).2 ⟨(u' W w).1, n1 W w⟩, div_one]
  have pw W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := (place_ev_pow w.1.1 (k W w).1 _).symm.trans ((congrArg _ d).trans (div_mem_and_ev_div w.1.1 (u W w).1 (u' W w).1 (n1 W w)).2)
  obtain ⟨x, xn, xe⟩ := E.2 ((X.ev W (y / y') / X.ev V (y / y') : Qb p) : ℂ_[p]) (by
    have := (k W w).2.2
    rw [← norm_algebraMap' ℂ_[p], map_sub, map_one, v0, sub_zero, norm_div] at this
    exact this.trans ((div_le_iff₀ (norm_pos_iff.2 sh.1)).2 n))
  have g := exp_norm ex_holds₂ hp norm_one.le ((IsUltrametricDist.norm_nsmul_le x (p ^ m)).trans xn)
  rw [← padicComplex_exp_pow_eq_exp_nsmul hp xn, xe, PadicComplex.coe_eq, ← map_pow, div_pow, pw W w, pw V sh.2.1, o, o', div_one, div_one, map_div₀, div_sub_one ((map_ne_zero _).2 (n1 W w)), norm_div, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, (a' W w).2.1, div_one,
    nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, padicComplex_norm_prime₄] at g
  rw [← (E.1 _ _ (s W w) (s' W w)).2.1, ← sub_add_sub_cancel _ (X.ev W f : ℂ_[p]), ← sub_add_sub_cancel (X.ev W f : ℂ_[p]) (X.ev W f' : ℂ_[p])]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_sub_rev _ _).trans_le (a W w).1) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (g.trans_le ((mul_le_mul_of_nonneg_left xn (by positivity)).trans_eq (pow_succ _ m).symm)) (a' W w).1)))
theorem sheet_recentre_at_place_and_places_subset (h : A.IsDiscSheet₂ t V ρ b) (c : V ∉ A.C) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) {r : Qb p} (r0 : r ≠ 0) (l : ‖r‖ ≤ ‖ρ‖) :
    W ∉ A.C ∧ A.IsDiscSheet₂ (t - X.c (X.ev W t)) W r b ∧ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c (X.ev W t)) W r b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := by
  obtain ⟨ht, hJ, v0, sh, k⟩ := h
  have nc : ∀ U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, U ∉ A.C := fun U u m => by
    obtain ⟨s, j, r⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 0).2 U ⟨u.1.1, u.1.2.1, k U u m⟩ V ⟨sh.2.1.1.1, sh.2.1.1.2.1, v0⟩
    exact c (r ▸ (A.st U m).2 s (sh.2.2.2.2 s j U u (r ▸ sh.2.1)))
  obtain ⟨a, d⟩ := Sh_recenter sh w r0 l
  have q : t - X.c (X.ev W t) - X.c (-X.ev W t) = t := by simp
  obtain ⟨f, g⟩ := sheet_of_sheet_sub_const (q.symm ▸ a :)
  rw [q] at f
  have i : PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c (X.ev W t)) W r b ⊆ _ := fun U u => ((d U).1 (f.ge u)).1
  exact ⟨nc W w, ⟨fun o => ht (by simpa [c_eq_algebraMap₂] using o.add (isAlgebraic_algebraMap (X.ev W t))), fun s j => mem_Fx_iff_forall_apply_eq.2 (by
    rintro _ rfl; rw [map_sub, mem_Fx_iff_forall_apply_eq.1 (hJ j) t rfl, mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 j) _ ⟨_, rfl⟩]), by rw [(sub_const_mem_iff_and_ev_sub_const w.1.1).2 w.1.2.1, sub_self], g, fun U u m => (nc U (i u) m).elim⟩, i⟩
theorem ev_mul_value_eq_series_theta (h : A.Lo t V ρ b e 0 φ) (c : V ∉ A.C) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) {x} (k : A.HasValueAtPlace₅ (t - X.c (X.ev W t)) W e x) : X.ev W t * x = ser (CurvesOverTowers.th φ) (X.ev W t) := by
  have r0 := norm_pos_iff.2 h.2.1.2.2.2.1.1
  obtain ⟨r, b', ψ, o, rfl⟩ := k
  obtain ⟨r', ⟨r1, r2⟩, r3⟩ := ((((eventually_norm_lt_norm_of_ne_zero r).and (eventually_norm_lt_norm_of_ne_zero ρ)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  obtain ⟨-, sh, i⟩ := sheet_recentre_at_place_and_places_subset hp h.2.1 c w r3 (r2 h.2.1.2.2.2.1.1).le
  replace r1 := (r1 o.2.1.2.2.2.1.1).le
  replace o : A.Lo _ W r' b e 0 ψ := ⟨l2_bd o.1 (norm_nonneg _) r1, l2_lr' hp o.2 r1 sh⟩
  have E := (ex_holds₂ p ℂ_[p] hp norm_one.le).1
  have s U u := norm_ser_le_inv_of_bound h.1 (norm_ev_le_of_mem_sheet (W := U) h.2.1 u)
  have s' U (u : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : ‖ser φ (X.ev U t) - ser φ (X.ev W t)‖ ≤ (p : ℝ)⁻¹ := sub_eq_add_neg (ser φ _) _ ▸ padicComplex_norm_add_le_of_le₄ (s U u) ((norm_neg _).trans_le (s W w))
  have q U := series_ev_eq_of_norm_sub_exp_le hp (W := U) o (ψ := fun U => ser φ (X.ev U t) - ser φ (X.ev W t)) (fun U u => s' U (i u)) fun m => by
    obtain ⟨y, f, q, -, ei, u⟩ := h.2.2.2 m
    have a U v := l2_ne hp (s U v) (u U v).2
    have n0 : X.ev W f ≠ 0 := fun z => by simpa [z] using (a W w).2.1
    obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (X.ev W f)⁻¹ (NeZero.pos (p ^ m))
    refine ⟨X.c k * y, X.c (X.ev W f)⁻¹ * f, by rw [mul_pow, ← map_pow, hk, q]; simp [l1_ap], by rw [place_ev_c_mul w.1.1 _ (u W w).1, inv_mul_cancel₀ n0],
      fun s j => by rw [map_mul, ei s j, mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 j) _ ⟨_, rfl⟩, mul_left_comm], fun U v => ⟨mul_mem (c_mem_valuationSubring v.1.1 _) (u U (i v)).1, ?_⟩⟩
    have x := (E _ _ (s' U (i v)) (s W w)).2.2 (.all _ _)
    have n1 := (l2_ne hp (m := 0) (s' U (i v)) (by rw [sub_self]; simp)).2.2
    rw [sub_add_cancel] at x
    rw [← le_div_iff₀ (pow_pos (zero_lt_one.trans one_lt_prime_real₃) _), one_div, ← inv_pow, place_ev_c_mul v.1.1 _ (u U (i v)).1, ← one_mul ‖_‖, ← (a W w).2.1, ← norm_mul, mul_sub, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_mul,
      mul_inv_cancel_left₀ n0, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, ← sub_add_sub_cancel _ (exp (ser φ (X.ev U t)))]
    refine padicComplex_norm_add_le_of_le₄ (a U (i v)).1 ?_
    rw [x, mul_comm, ← sub_mul, norm_mul, n1, mul_one, norm_sub_rev]
    exact (a W w).1
  have r4 := norm_pos_iff.2 r3
  have n := norm_lt_prime_mul_of_norm_le r0 (norm_ev_le_of_mem_sheet h.2.1 w)
  have z0 := norm_lt_prime_mul_of_norm_le (p := p) (z := 0) r4 (by simp)
  have a1 : AnalyticAt ℂ_[p] (fun y => hnS φ (X.ev W t + y) - hnS φ (X.ev W t)) 0 := (AnalyticAt.comp_of_eq (analyticAt_hnS h.1 n) (analyticAt_const.add analyticAt_id) (add_zero _)).sub analyticAt_const
  have tn : Tendsto (algebraMap (Qb p) ℂ_[p]) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨((continuous_algebraMap _ _).tendsto' 0 0 (map_zero _)).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun y o => (map_ne_zero _).2 o⟩
  have := (((analyticAt_hnS o.1 z0).frequently_eq_iff_eventually_eq a1).1 (tn.frequently (((eventually_norm_lt_norm_of_ne_zero ((p : Qb p) * r')).filter_mono nhdsWithin_le_nhds).mono fun y l => by
    replace l : ‖y‖ ≤ (p : ℝ)⁻¹ * ‖r'‖ := by simpa only [norm_mul, norm_prime_padicAlgClosure] using (l (mul_ne_zero (NeZero.ne _) r3)).le
    obtain ⟨U, u, rfl⟩ := (sh.2.2.2.1.2.2.2.1 y (by simpa [sh.2.2.1] using l.trans (mul_le_of_le_one_left (norm_nonneg _) l2_q1.le))).2.1
    refine (q U u l).trans ?_
    rw [(sub_const_mem_iff_and_ev_sub_const u.1.1).2 (i u).1.2.1, map_sub]
    exact congrArg (hnS φ · - _) (add_sub_cancel _ _).symm).frequently))
  rw [← deriv_seriesSum_zero_eq_coeff_one (norm_zero.symm.trans_lt z0) o.1, Filter.EventuallyEq.deriv_eq this, deriv_sub_const, deriv_comp_const_add, add_zero]
  exact (seriesSum_euler_eq_mul_deriv h.1 n).symm
theorem sum_mul_coeff_eq_zero_of_sum_class_eq_zero {I : Type} [Fintype I] {e : I → X.Au → ℤ_[p]} {φ : I → ℕ → ℂ_[p]} {w : I → ℂ_[p]} (al : A.AllClassesExpandOnSheet t V ρ b) (u : ∀ i, A.Lo t V ρ b (e i) 0 (φ i)) (z : ∀ s ∈ A.J, ∑ i, w i * zC p (e i s) = 0) (n : ℕ) : ∑ i, w i * φ i n = 0 := by
  classical
  have L := l2_holds p X hp A t V
  obtain ⟨c₀, φ₀, h₀⟩ := al.2 0 (l2_h0 (pure_le_nhds 0))
  obtain ⟨a, v⟩ : ∃ a : I → ℂ_[p], ∀ i, φ i n = a i := ⟨_, fun _ => rfl⟩
  simp only [v]
  have k : ∀ q : I → ℚ_[p], (∀ s ∈ A.J, ∑ i, q i * e i s = 0) → ∑ i, q i • a i = 0 := fun q o => by
    obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) q
    choose y hy using hm
    replace hy : ∀ i, (y i : ℚ_[p]) = m.1 * q i := hy
    have : ∀ F : Finset I, ∃ c', A.Lo t V ρ b (∑ i ∈ F, y i • e i) c' (φ₀ + ∑ i ∈ F, zC p (y i) • φ i) := fun F => by
      induction F using Finset.induction_on with
      | empty => exact ⟨c₀, by simpa using h₀⟩
      | insert i F n ih => exact ih.elim fun c' g => ⟨_, by rw [Finset.sum_insert n, Finset.sum_insert n, add_comm (y i • _), add_comm (zC p _ • _), ← add_assoc]; exact (L _ _ _ _ _ g).2.1 _ _ _ _ (u i)⟩
    obtain ⟨c', g⟩ := this Finset.univ
    rw [show ∑ i, y i • e i = 0 from funext fun s => (em (s ∈ A.J)).elim (fun n => Subtype.ext (by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul, hy, mul_assoc, ← Finset.mul_sum, o s n, mul_zero]; rfl))
      fun n => by simp [fun i => (u i).2.2.1.2.1 s n]] at g
    have := congrFun ((L _ _ _ _ _ g).1 _ _ _ _ h₀).2 n
    simp only [Pi.add_apply, add_eq_left, Finset.sum_apply, Pi.smul_apply, v, smul_eq_mul, show ∀ i, zC p (y i) = zC p m.1 * algebraMap _ _ (q i) from fun i => (congrArg (algebraMap ℚ_[p] ℂ_[p]) (hy i)).trans (map_mul _ _ _),
      mul_assoc, ← Finset.mul_sum] at this
    simpa only [Algebra.smul_def] using (mul_eq_zero.1 this).resolve_left (by rw [← norm_eq_zero, norm_zC₂, norm_eq_zero]; exact nonZeroDivisors.coe_ne_zero m)
  let W := Submodule.span ℚ_[p] (Set.range w)
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (Set.finite_range w)
  let β := Module.finBasis ℚ_[p] W
  let x : I → W := fun i => ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
  have r : ∀ i, w i = ∑ j, β.repr (x i) j • (β j).1 := fun i => (congrArg W.subtype (β.sum_repr (x i)).symm).trans (by rw [map_sum]; rfl)
  simp only [r, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [smul_mul_assoc, ← mul_smul_comm, ← Finset.mul_sum]
  rw [k _ fun s n => ?_, mul_zero]
  have : ∑ i, (e i s : ℚ_[p]) • x i = 0 := Subtype.ext (by simpa [x, Algebra.smul_def, mul_comm] using (show ∑ i, w i * algebraMap ℚ_[p] ℂ_[p] (e i s) = 0 from z s n))
  simpa [mul_comm] using congrArg (β.repr · j) this
theorem sum_mul_series_theta_eq_zero_of_sum_class_eq_zero {I : Type} [Fintype I] {e : I → X.Au → ℤ_[p]} {φ : I → ℕ → ℂ_[p]} {w : I → ℂ_[p]} (al : A.AllClassesExpandOnSheet t V ρ b) (u : ∀ i, A.Lo t V ρ b (e i) 0 (φ i)) (o : ∀ s ∈ A.J, ∑ i, w i * zC p (e i s) = 0) (n : ‖z‖ ≤ ‖ρ‖) :
    ∑ i, w i * ser (CurvesOverTowers.th (φ i)) z = 0 := (hasSum_sum fun i _ => (summable_coeff_mul_pow_of_bound (coeffBound_theta_of_pos (norm_pos_iff.2 al.1.2.2.2.1.1) (u i).1) n).hasSum.mul_left (w i)).unique (by
  convert hasSum_zero with k
  rw [← mul_zero (k * z ^ k), ← sum_mul_coeff_eq_zero_of_sum_class_eq_zero hp al u o k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [CurvesOverTowers.th]; ring)
def closedSubgroupSmCondition (K : Subgroup (padicAbsGaloisGroup p)) : Prop := IsClosed (K : Set (padicAbsGaloisGroup p)) ∧ ∀ B, HasFewCyclicDegreePExtensions B → IsClosed (B : Set (padicAbsGaloisGroup p)) → HasFewCyclicDegreePExtensions (B ⊓ K)
omit hp in
theorem closedSubgroupSmCondition_inf {K L : Subgroup (padicAbsGaloisGroup p)} (a : closedSubgroupSmCondition K) (c : closedSubgroupSmCondition L) : closedSubgroupSmCondition (K ⊓ L) := ⟨a.1.inter c.1, fun B s o => inf_assoc B K L ▸ c.2 _ (a.2 B s o) (o.inter a.1)⟩
omit hp in
theorem closedSubgroupSmCondition_normalCore {K : Subgroup (padicAbsGaloisGroup p)} (a : closedSubgroupSmCondition K) (U : OpenSubgroup (padicAbsGaloisGroup p)) (n : ∀ u ∈ U, ∀ k ∈ K, u⁻¹ * k * u ∈ K) : closedSubgroupSmCondition K.normalCore := by
  classical
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := Fintype.ofFinite (_ ⧸ U.toSubgroup)
  have c : ∀ σ, closedSubgroupSmCondition (K.comap (MulAut.conj σ).toMonoidHom) := fun σ => ⟨a.1.preimage (IsTopologicalGroup.continuous_conj σ), fun B s o => by
    convert small_comap_conj (a.2 _ (small_comap_conj s σ⁻¹) (o.preimage (IsTopologicalGroup.continuous_conj σ⁻¹))) σ using 1
    ext x; simp [mul_assoc]⟩
  have : ∀ F : Finset (_ ⧸ U.toSubgroup), closedSubgroupSmCondition (⨅ q ∈ F, K.comap (MulAut.conj q.out⁻¹).toMonoidHom) := fun F => by
    induction F using Finset.induction_on with
    | empty => exact ⟨by simp, by simp +contextual⟩
    | insert q F _ h => rw [Finset.iInf_insert]; exact closedSubgroupSmCondition_inf (c _) h
  convert this Finset.univ using 1
  refine Subgroup.ext fun x => ⟨fun m => Subgroup.mem_iInf.2 fun q => Subgroup.mem_iInf.2 fun _ => m _, fun m g => ?_⟩
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g⁻¹
  have := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 m (g⁻¹ : padicAbsGaloisGroup p)) (Finset.mem_univ _)
  rw [e] at this
  simpa [mul_assoc] using n _ (inv_mem u.2) _ this
theorem exists_normal_closedSubgroupSmCondition_fixing_zero (sm : SmallGroupProperties) (bv : SmallTowerSecondLemma) {d : SheetWithZero 2 X} (z : IsSimpleZeroOffCusps A e d) : ∃ N : Subgroup (padicAbsGaloisGroup p), N.Normal ∧ closedSubgroupSmCondition N ∧ ∀ σ ∈ N, σ • d.z = d.z := by
  obtain ⟨m1, -, -, m4⟩ := sm p hp
  obtain ⟨k, U, π, c, h⟩ := (bv p X hp A).2
  obtain ⟨η, hη⟩ := (kummerExponentsExist_holds p hp 2).1
  have o := z.1 η hη
  have sh := z.2.2.2.2.1
  obtain ⟨S, f, hS⟩ := nearOne_inter h (levelsRanksParameters_holds p X hp A).2.2.1
  obtain ⟨U₁, u⟩ := exists_openSubgroup_res_lift_stabilizer sh.2.2.2.1.2.1.1.1 (f.insert (d.τ 1))
  let K := π.ker.map U.toSubgroup.subtype
  have ix : ∀ (V : OpenSubgroup (padicAbsGaloisGroup p)), closedSubgroupSmCondition V.toSubgroup := fun V => ⟨V.isClosed, fun B s _ => m1 B _ s fun o =>
    have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
    V.toSubgroup.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero ((Subgroup.inf_relIndex_left _ _).symm.trans o))⟩
  have M : ∀ B, HasFewCyclicDegreePExtensions B → IsClosed (B : Set (padicAbsGaloisGroup p)) → HasFewCyclicDegreePExtensions (B ⊓ K) ∧ HasFewCyclicDegreePExtensions (B ⊓ (U.toSubgroup ⊓ padicInertiaSubgroup p)) := fun B s q => by
    have : CompactSpace (B ⊓ U.toSubgroup : Subgroup _) := isCompact_iff_compactSpace.1 (q.inter U.isClosed).isCompact
    obtain ⟨x, y⟩ := m4 (B ⊓ U.toSubgroup : Subgroup _) (Subgroup.subtype _) (Subgroup.subtype _) k (π.comp (Subgroup.inclusion inf_le_right)) continuous_subtype_val continuous_subtype_val
      (c.comp (continuous_subtype_val.subtype_mk _)) (by rw [Subgroup.range_subtype]; exact (ix U).2 B s q)
    rw [Subgroup.map_comap_eq, Subgroup.range_subtype, inf_assoc] at y
    refine ⟨?_, y⟩
    convert x using 1
    exact Subgroup.ext fun σ => ⟨fun ⟨a, τ, b, e⟩ => ⟨⟨τ, (show τ.1 = σ from e) ▸ a, τ.2⟩, b, e⟩, fun ⟨τ, b, e⟩ => ⟨(show τ.1 = σ from e) ▸ τ.2.1, ⟨τ, τ.2.2⟩, b, e⟩⟩
  have pK : closedSubgroupSmCondition (K ⊓ (U.toSubgroup ⊓ padicInertiaSubgroup p)) := closedSubgroupSmCondition_inf ⟨U.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage c), fun B s q => (M B s q).1⟩ ⟨U.isClosed.inter (padicInertiaSubgroup_closed p), fun B s q => (M B s q).2⟩
  have nH : ∀ u, ∀ σ ∈ padicInertiaSubgroup p, u⁻¹ * σ * u ∈ padicInertiaSubgroup p := fun u σ m => (wildInertiaAndTameGroup_holds p hp _).2.1.2 fun a n => by
    simpa [← isom_bar u (u.symm _ - _)] using (wildInertiaAndTameGroup_holds p hp σ).2.1.1 m (u a) ((isom_bar u a).trans_le n)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (ser (CurvesOverTowers.th (CurvesOverTowers.th d.φ)) d.z) two_pos
  have fi := (henselSimpleZeros_holds p hp d.φ d.φ _ (norm_pos_iff.2 sh.2.2.2.1.1) o.2.2.1.1 o.2.2.1.1).2.2 _ _ w o.2.2.2.2.1 o.2.2.2.2.2 hw (K ⊓ (U.toSubgroup ⊓ padicInertiaSubgroup p) ⊓ U₁.toSubgroup) fun σ m => by
    obtain ⟨g, g1, g2, rfl⟩ := u σ m.2
    obtain ⟨⟨a, b⟩, n⟩ := hS g (Fx_le_Fx_of_subset (Set.subset_insert _ _) g1)
    obtain ⟨τ, r, q⟩ := m.1.1
    have := b.1 ((congrArg π (Subtype.ext q.symm)).trans r)
    exact res_smul_coeff_eq_of_isInertiaFixingClasses hp o ⟨n, m.1.2.2, this.1, this.2 e o.2.2.1.2.2.1, rfl⟩ g2 (mem_Fx_iff_forall_apply_eq.1 g1 _ (.inl rfl))
  obtain ⟨T, fT, hT⟩ := Nr_res_mem_of_closed_relIndex_ne_zero (Subgroup.isClosed_topologicalClosure _) (mt (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_topologicalClosure _)) fi) X
  obtain ⟨U₂, u₂⟩ := exists_openSubgroup_res_lift_stabilizer sh.2.2.2.1.2.1.1.1 fT
  refine ⟨_, inferInstance, closedSubgroupSmCondition_inf (closedSubgroupSmCondition_normalCore pK U fun v a σ ⟨⟨τ, r, q⟩, s, m⟩ => ⟨⟨_, π.normal_ker.conj_mem' τ r ⟨v, a⟩, q ▸ rfl⟩, U.toSubgroup.mul_mem (U.toSubgroup.mul_mem (U.toSubgroup.inv_mem a) s) a, nH v σ m⟩)
    (closedSubgroupSmCondition_normalCore (ix (U₁ ⊓ U₂)) (U₁ ⊓ U₂) fun v a σ s => mul_mem (mul_mem (inv_mem a) s) a), fun σ m => ?_⟩
  have a := Subgroup.normalCore_le _ m.2
  obtain ⟨g, g1, -, rfl⟩ := u₂ σ a.2
  have q := hT g g1 ⟨Subgroup.normalCore_le _ m.1, a.1⟩
  refine closure_minimal (t := {σ | σ • d.z = d.z}) ?_ (isClosed_eq (continuous_padicAbsGalois_orbit _) continuous_const) q
  intro τ r
  exact congrArg Prod.fst (show (galoisExtendCompletion τ d.z, galoisExtendCompletion τ w) = (d.z, w) from r)
end ProPGrothendieck.CurvesOverTowers

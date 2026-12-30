import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime]
theorem norm_add_le_of_norm_le₂ {u v : Qb p} {δ : ℝ} (a : ‖u‖ ≤ δ) (b : ‖v‖ ≤ δ) : ‖u + v‖ ≤ δ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
theorem norm_one_sub_mul_le {u v : Qb p} {δ : ℝ} (d : δ ≤ 1) (a : ‖1 - u‖ ≤ δ) (b : ‖1 - v‖ ≤ δ) : ‖1 - u * v‖ ≤ δ := by
  have : ‖u‖ ≤ 1 := by
    have := norm_add_le_of_norm_le₂ (u := 1) (v := u - 1) norm_one.le ((norm_sub_rev _ _).trans_le (a.trans d))
    rwa [add_sub_cancel] at this
  rw [show 1 - u * v = (1 - u) + u * (1 - v) by ring]
  exact norm_add_le_of_norm_le₂ a (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) this).trans b)
theorem norm_one_sub_pow_le₂ {u : Qb p} {δ : ℝ} (d : δ ≤ 1) (a : ‖1 - u‖ ≤ δ) (n : ℕ) : ‖1 - u ^ n‖ ≤ δ := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans a
  | succ n ih => rw [pow_succ]; exact norm_one_sub_mul_le d ih a
theorem exists_norm_one_sub_prod_eval_div_le (s : Multiset (Qb p)) (h : ∀ a ∈ s, 1 < ‖a‖) : ∃ δ < (1 : ℝ), ∀ z : Qb p, ‖z‖ ≤ 1 →
    ‖1 - (s.map fun a => X - C a).prod.eval z / (s.map fun a => X - C a).prod.eval 0‖ ≤ δ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, one_pos, by simp⟩
  | cons a s ih =>
    obtain ⟨δ, d, k⟩ := ih fun x m => h x (Multiset.mem_cons_of_mem m)
    have a1 := h a (Multiset.mem_cons_self _ _)
    have a0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans a1)
    have i := inv_lt_one_of_one_lt₀ a1
    refine ⟨max δ ‖a‖⁻¹, max_lt d i, fun z m => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_mul, ← div_mul_div_comm]
    refine norm_one_sub_mul_le (max_lt d i).le (le_max_of_le_right ?_) ((k z m).trans (le_max_left _ _))
    rw [show 1 - eval z (X - C a) / eval 0 (X - C a) = z * a⁻¹ by simp; field_simp; ring, norm_mul, norm_inv]
    exact mul_le_of_le_one_left (by positivity) m
theorem exists_mul_pow_le_of_lt_one {δ K ε : ℝ} (d0 : 0 ≤ δ) (d : δ < 1) (e : 0 < ε) : ∃ n : ℕ, K * δ ^ n ≤ ε :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one d0 d).const_mul K).eventually (eventually_le_nhds (by simpa using e))).exists
theorem exists_polynomial_approx_div_on_closedBall {P Q : (Qb p)[X]} (q : Q.Monic) (h : ∀ z, ‖z‖ ≤ 1 → Q.eval z ≠ 0) {K ε : ℝ} (k : ∀ z, ‖z‖ ≤ 1 → ‖P.eval z / Q.eval z‖ ≤ K) (e : 0 < ε) :
    ∃ g : (Qb p)[X], (∀ σ : Qb p →+* Qb p, P.map σ = P → Q.map σ = Q → g.map σ = g) ∧ ∀ z, ‖z‖ ≤ 1 → ‖P.eval z / Q.eval z - g.eval z‖ ≤ ε := by
  obtain ⟨δ, d, l⟩ := exists_norm_one_sub_prod_eval_div_le Q.roots fun a m => not_le.1 fun n => h a n (isRoot_of_mem_roots m)
  rw [← (IsAlgClosed.splits Q).eq_prod_roots_of_monic q] at l
  have d0 := (norm_nonneg _).trans (l 0 (by simp))
  obtain ⟨n, hn⟩ := exists_mul_pow_le_of_lt_one (K := K) d0 d e
  have q0 := h 0 (by simp)
  refine ⟨P * C (Q.eval 0)⁻¹ * ∑ i ∈ Finset.range n, (1 - Q * C (Q.eval 0)⁻¹) ^ i, fun σ a b => ?_, fun z m => ?_⟩
  · have : σ (Q.eval 0) = Q.eval 0 := by rw [← coeff_zero_eq_eval_zero, ← coeff_map, b]
    simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, a, b, this]
  · have g := mul_neg_geom_sum (1 - Q.eval z / Q.eval 0) n
    have : P.eval z / Q.eval z - (P * C (Q.eval 0)⁻¹ * ∑ i ∈ Finset.range n, (1 - Q * C (Q.eval 0)⁻¹) ^ i).eval z = P.eval z / Q.eval z * (1 - Q.eval z / Q.eval 0) ^ n := by
      have := h z m
      simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_one, ← div_eq_mul_inv]
      rw [eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 g)]
      field_simp
      ring
    rw [this, norm_mul, norm_pow]
    exact (mul_le_mul (k z m) (pow_le_pow_left₀ (norm_nonneg _) (l z m) n) (by positivity) ((norm_nonneg _).trans (k z m))).trans hn
variable {X : ClosedCurveField p}
theorem aeval_map_res_eq {s : X.Au} {T : X.Ω} (h : s T = T) (P : (Qb p)[X]) : aeval T (P.map (X.res s : Qb p →+* Qb p)) = s (aeval T P) := by
  induction P using Polynomial.induction_on' with
  | add a b i j => rw [Polynomial.map_add, map_add, map_add, map_add, i, j]
  | monomial n a => rw [map_monomial, aeval_monomial, aeval_monomial, map_mul, map_pow, h, ← c_eq_algebraMap₂, ← c_eq_algebraMap₂, ← c_res_eq_apply_c]; rfl
theorem exists_polynomial_approx_on_disc (hp : p ≠ 2) {c : AnnulusChart X} (z : c.ϖ = 0) (g : c.g = 1) {F : X.Ω} (i : ∀ s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), s F = F) (m : ∀ W ∈ c.Y, F ∈ W) {ε : ℝ} (e : 0 < ε) :
    ∃ g : (Qb p)[X], (∀ s : X.Au, s (c.τ 0) = c.τ 0 → s F = F → g.map (X.res s : Qb p →+* Qb p) = g) ∧ ∀ W ∈ c.Y, ‖X.ev W F - g.eval (X.ev W (c.τ 0))‖ ≤ ε := by
  obtain ⟨K, hK⟩ := rankOnePlace_bd padicSimpson_w0.gm hp z m padicSimpson_w0.ev
  obtain ⟨P, Q, q, co, rfl⟩ := exists_monic_coprime_aeval_div c.tr ((mem_adjoin_iff_fixed c.tr).2 i)
  have n := fun W (w : W ∈ c.Y) => denom_eval_ne_zero_of_mem_place c.tr w.1 w.2.1 q.ne_zero co (m W w)
  have pt : ∀ x : Qb p, ‖x‖ ≤ 1 → ∃ W ∈ c.Y, X.ev W (c.τ 0) = x := fun x a => by
    obtain ⟨W, w⟩ := PP_singleton_nonempty c.tr x
    have l : X.ev W (c.τ 0) = x := w.2.2
    exact ⟨W, ⟨w.1, w.2.1, by simp [z], l ▸ a, by simp [g]⟩, l⟩
  obtain ⟨u, a, b⟩ := exists_polynomial_approx_div_on_closedBall (P := P) (K := K) q (fun x a => by obtain ⟨W, w, rfl⟩ := pt x a; exact n W w)
    (fun x a => by obtain ⟨W, w, rfl⟩ := pt x a; rw [← (value_aeval_div w.1 w.2.1 P (n W w)).2]; exact (hK W w).2) e
  refine ⟨u, fun s k l => ?_, fun W w => by rw [(value_aeval_div w.1 w.2.1 P (n W w)).2]; exact b _ w.2.2.2.1⟩
  have q' := q.map (X.res s : Qb p →+* Qb p)
  rw [map_div₀, ← aeval_map_res_eq k, ← aeval_map_res_eq k, div_eq_div_iff (aeval_ne_zero_of_transcendental c.tr q'.ne_zero) (aeval_ne_zero_of_transcendental c.tr q.ne_zero), ← map_mul, ← map_mul] at l
  have l := (transcendental_iff_injective.1 c.tr) l
  have E : Q.map (X.res s : Qb p →+* Qb p) = Q := (eq_of_monic_of_dvd_of_natDegree_le q q' (co.symm.dvd_of_dvd_mul_left ⟨_, by rw [← l, mul_comm]⟩) natDegree_map_le)
  rw [E] at l
  exact a _ (mul_right_cancel₀ q.ne_zero l) E
theorem exists_invariant_approx_on_sheet (hp : p ≠ 2) {c : AnnulusChart X} (z : c.ϖ = 0) {t B J V ρ b} (h : PadicSimpsonCocycles.IsChartInSheetDisc t B J c V ρ b) {f : X.Ω} (fj : ∀ s ∈ J, s f = f) (m : ∀ W ∈ c.Y, f ∈ W) {ε : ℝ} (e : 0 < ε) :
    ∃ F, (∀ s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), s F = F) ∧ (∀ W ∈ c.Y, F ∈ W) ∧ (∀ s : X.Au, s (c.τ 0) = c.τ 0 → s f = f → s b = b → s F = F) ∧
      ∀ W ∈ c.Y, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ‖X.ev W f - X.ev W F‖ ≤ ε := by
  classical
  obtain ⟨K, hK⟩ := rankOnePlace_bd padicSimpson_w0.gm hp z m padicSimpson_w0.ev
  obtain ⟨δ', d', hd'⟩ := exists_norm_eval_sq_sub_le_lt_one h padicSimpson_w0.gm hp
  set δ := max δ' 0
  have d : δ < 1 := max_lt d' one_pos
  have d0 : 0 ≤ δ := le_max_right _ _
  have hd : ∀ W ∈ c.Y, ‖X.ev W b‖ * ‖1 - X.ev W b‖ ≤ δ := fun W w => by
    rw [norm_sub_rev, ← norm_mul, mul_sub_one, ← sq]; exact (hd' W w).trans (le_max_left _ _)
  have u1 : ∀ y : Qb p, ‖y‖ < 1 → ‖1 - y‖ = 1 := fun y l => by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact l.ne'), norm_neg, norm_one, max_eq_left l.le]
  obtain ⟨n, hn⟩ := exists_mul_pow_le_of_lt_one (K := K) d0 d e
  let y := f * (1 - (1 - b ^ n) ^ n)
  have m1 := fun W (w : W ∈ c.Y) => sub_mem (one_mem W) (pow_mem (eval_near_zero_or_one h w).1 n)
  have m2 := fun W w => sub_mem (one_mem W) (pow_mem (m1 W w) n)
  have ym : ∀ W ∈ c.Y, y ∈ W := fun W w => mul_mem (m W w) (m2 W w)
  have ye : ∀ W ∈ c.Y, X.ev W y = X.ev W f * (1 - (1 - X.ev W b ^ n) ^ n) := fun W w => by
    rw [place_ev_mul w.1 (m W w) (m2 W w), place_ev_sub w.1 (one_mem _) (pow_mem (m1 W w) n), place_ev_pow w.1 (m1 W w), place_ev_sub w.1 (one_mem _) (pow_mem (eval_near_zero_or_one h w).1 n),
      place_ev_pow w.1 (eval_near_zero_or_one h w).1, placeValue_one w.1]
  have ys : ∀ s : X.Au, s f = f → s b = b → s y = y := fun s k l => by simp only [y, map_mul, map_sub, map_pow, map_one, k, l]
  have mk : ∀ W ∈ c.Y, ∀ x : Qb p, ‖x‖ ≤ δ ^ n → ‖X.ev W f * x‖ ≤ ε := fun W w x l => by
    rw [norm_mul]; exact (mul_le_mul (hK W w).2 l (norm_nonneg _) ((norm_nonneg _).trans (hK W w).2)).trans hn
  obtain ⟨C, hC, -⟩ := prod_conjugates_eq_map_minpoly c.tr y
  have pm : ∀ s : X.Au, (∀ x ∈ C, s x ∈ C) → s (∑ x ∈ C, x) = ∑ x ∈ C, x := fun s k => by
    have : C.image s = C := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 k) (by rw [Finset.card_image_of_injective _ s.injective])
    rw [map_sum, ← Finset.sum_image (f := fun x => x) s.injective.injOn, this]
  have cm : ∀ W ∈ c.Y, ∀ x ∈ C, x ∈ W := fun W w x a => by
    obtain ⟨s, k, rfl⟩ := (hC x).1 a
    simpa using (apply_mem_smul_valuationSubring_iff (s := s)).2 (ym _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem k) w))
  refine ⟨∑ x ∈ C, x, fun s k => pm s fun x a => ?_, fun W w => sum_mem (cm W w), fun s k l o => pm s fun x a => ?_, fun W w sp => ?_⟩
  · obtain ⟨g, l, rfl⟩ := (hC x).1 a
    exact (hC _).2 ⟨s * g, mul_mem k l, rfl⟩
  · obtain ⟨g, r, rfl⟩ := (hC x).1 a
    obtain ⟨r1, r2⟩ := mem_fx_insert_tau_iff.1 r
    have k := mem_chartGroup_iff_fixes_coord.2 k
    refine (hC _).2 ⟨s * g * s⁻¹, mem_fx_insert_tau_iff.2 ⟨mul_mem (mul_mem k r1) (inv_mem k), Fx_Cs_normal.conj_mem _ r2 _⟩, ?_⟩
    conv_lhs => rw [← ys s l o]
    simp
  have yC : y ∈ C := (hC _).2 ⟨1, one_mem _, rfl⟩
  rw [place_ev_sum w.1 _ _ (cm W w), ← Finset.add_sum_erase _ _ yC, ← sub_sub, sub_eq_add_neg]
  refine norm_add_le_of_norm_le₂ ?_ ?_
  · rw [ye W w, ← mul_one_sub, sub_sub_cancel]
    refine mk W w _ ?_
    have := hd W w
    have k := u1 _ ((norm_sub_rev _ _).trans_lt sp.2)
    rw [sub_sub_cancel] at k
    rw [k, one_mul] at this
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_pow_le₂ d.le this n) n
  rw [norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e.le fun x a => ?_
  obtain ⟨ne, a⟩ := Finset.mem_erase.1 a
  obtain ⟨s, k, rfl⟩ := (hC x).1 a
  have w' : s⁻¹ • W ∈ c.Y := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem k) w
  have := ev_smul_apply_of_fixes_c w'.1 (mem_Fx_insert_Cs_iff.1 k).2 (ym _ w')
  rw [smul_inv_smul] at this
  rw [this, ye _ w']
  refine mk _ w' _ (norm_one_sub_pow_le₂ (pow_le_one₀ d0 d.le) ?_ n)
  have l := (eval_near_zero_or_one h w').2.resolve_right fun l => by
    have j : s ∈ J := h.1.2.2.2.2 s (fx_insert_eq_fx_insert_tau h ▸ k) _ ((mem_Sp_iff_norm_ev_sub_one_lt h w').2 l) (by rwa [smul_inv_smul])
    exact ne (ys s (fj s j) (h.1.2.2.1 s j))
  have := hd _ w'
  rw [u1 _ l, mul_one] at this
  rw [sub_sub_cancel, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) this n
end
theorem s2p_of (hR : RestrictionCompositionFormRules ∧ OrderOfZeroOfForms ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ GeneratorsAndCharacterOnLine) (s0 : S0) : S2' := by
  intro p _ X hp Q _ _ _ _ _ _ A N Δ V ρ b sq hΔ f fl ε e fΔ fm
  obtain ⟨⟨b', sq', bΔ⟩, un, -⟩ := s0 p X hp Q A N Δ V ρ b sq hΔ
  obtain ⟨⟨J, hJ, -, mp⟩, -⟩ := hR.1 p X hp A.t A.B A.J Q A.π A.mp N
  have mp := mp Q id continuousOn_id fun _ _ _ _ => rfl
  have eJ : A.LayerAutomorphismSet N.toSubgroup = J := Set.ext fun s => (hJ s).symm
  have sh : IsSheetOverDisc X A.t A.B J V ρ b' := eJ ▸ sq'
  obtain ⟨c, ec, z, g⟩ := rankOnePlace_chart mp.rc.1 (X.ev V A.t) sh.1 1 rankOnePlace_un1
  have h : PadicSimpsonCocycles.IsChartInSheetDisc A.t A.B J c V ρ b' := ⟨sh, mp.ft, mp.rc, _, _, by simp, le_rfl, ec⟩
  have r0 := norm_pos_iff.2 sh.1
  have eT : c.τ 0 = X.c ρ⁻¹ * (A.t - X.c (X.ev V A.t)) := by
    rw [sub_eq_of_eq_add' ec, ← mul_assoc, ← map_mul, inv_mul_cancel₀ sh.1, map_one, one_mul]
  have Y : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b', W ∈ c.Y ∧ X.ev W (c.τ 0) = (X.ev W A.t - X.ev V A.t) / ρ := fun W m => by
    have a := sub_mem m.1.2.1 (c_mem_valuationSubring m.1.1 (X.ev V A.t))
    have k : X.ev W (c.τ 0) = (X.ev W A.t - X.ev V A.t) / ρ := by
      rw [eT, place_ev_c_mul m.1.1 _ a, place_ev_sub m.1.1 m.1.2.1 (c_mem_valuationSubring m.1.1 _), placeValue_const m.1.1, inv_mul_eq_div]
    refine ⟨⟨m.1.1, eT ▸ mul_mem (c_mem_valuationSubring m.1.1 _) a, by simp [z], ?_, by simp [g]⟩, k⟩
    rw [k, norm_div, div_le_one r0]
    exact mem_closedBall_iff_norm.1 m.1.2.2
  have fx : ∀ s ∈ Δ, ∀ x ∈ V.1, s x = x → X.res s (X.ev V x) = X.ev V x := fun s k x a l => by
    rw [← ev_smul_apply_eq_res_ev V.2.1 s a, (hΔ s k).2.1, l]
  obtain ⟨F, F1, F2, F3, F4⟩ := exists_invariant_approx_on_sheet hp z h (fun s k => fl s ((hJ s).1 k)) (fun W w => fm W (chartPlaces_subset_placesOver_closedBall h w)) e
  obtain ⟨u, u1, u2⟩ := exists_polynomial_approx_on_disc hp z g F1 F2 e
  have ap : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b', ‖X.ev W f - u.eval ((X.ev W A.t - X.ev V A.t) / ρ)‖ ≤ ε := fun W w => by
    have := norm_add_le_of_norm_le₂ (F4 W (Y W w).1 w) (u2 W (Y W w).1)
    rwa [sub_add_sub_cancel, (Y W w).2] at this
  have uk : ∀ i, u.coeff i ∈ Cu.Kf Δ := fun i => Subfield.subset_closure fun s k => by
    have T : s (c.τ 0) = c.τ 0 := by
      rw [eT, map_mul, map_sub, ← c_res_eq_apply_c, ← c_res_eq_apply_c, map_inv₀, (hΔ s k).2.2.1, (hΔ s k).1, fx s k _ V.2.2.1 (hΔ s k).1]
    have := congrArg (coeff · i) (u1 s T (F3 s T (fΔ s k) (bΔ s k)))
    simpa using this
  refine ⟨u + C (X.ev V f - u.coeff 0), fun i => ?_, by simp, fun W w => ?_⟩
  · rw [coeff_add, coeff_C]
    refine add_mem (uk i) ?_
    split_ifs
    · exact sub_mem (Subfield.subset_closure fun s k => fx s k f (fm V sh.2.1.1) (fΔ s k)) (uk 0)
    · exact zero_mem _
  · have a := ap V sh.2.1
    rw [sub_self, zero_div, ← coeff_zero_eq_eval_zero, ← norm_neg] at a
    rw [eval_add, eval_C, ← sub_sub, sub_eq_add_neg]
    exact norm_add_le_of_norm_le₂ (ap W (un b' sq' ▸ w)) a
end ProPGrothendieck.HyperbolicCurves

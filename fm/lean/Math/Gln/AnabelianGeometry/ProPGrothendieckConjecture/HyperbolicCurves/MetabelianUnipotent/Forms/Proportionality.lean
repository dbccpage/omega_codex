import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedPlaces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion Topology NormedSpace
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {t w : X.Ω} {B B' : Set (Qb p)} {J : Subgroup X.Au} {l l' : X.Au → ℂ_[p]}
theorem det_eq_zero_of_scaled_det_eq_zero {x y a b c d : ℂ_[p]} (n : x ≠ 0) (m : y ≠ 0) (h : y * d * (x * a) - y * c * (x * b) = 0) : a * d - b * c = 0 := mul_left_cancel₀ (mul_ne_zero n m) (by linear_combination h)
theorem det_eq_zero_of_rows_proportional {x y a b c d : ℂ_[p]} (n : x ≠ 0) (h : a * y - b * x = 0) (k : c * y - d * x = 0) : a * d - b * c = 0 := mul_left_cancel₀ n (by linear_combination c * h - a * k)
include hp
theorem eventually_places_over_mem_compl (ht : Transcendental (Qb p) t) (hw : Transcendental (Qb p) w) (hB : B.Finite) : ∀ᶠ z in cofinite, ∀ V ∈ X.PP w {z}, V ∈ X.PP t Bᶜ := by
  have k := fun b => ((ev_holds₂ p X hp).2 w hw).2.2 (t - X.c b) (sub_ne_zero.2 fun e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨b, e.symm⟩))
  filter_upwards [k 0, (eventually_all_finite hB).2 fun b _ => k b] with z h0 h V v
  have m : t ∈ V := by simpa using ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (h0 V v)).1
  exact ⟨v.1, m, fun o => (valuation_sub_placeValue_lt_one v.1 m).ne (h _ o V v)⟩
theorem exists_Rc_change_of_parameter (ht : Transcendental (Qb p) t) (hw : Transcendental (Qb p) w) (hB : B.Finite) :
    ∃ B' : Set (Qb p), B'.Nonempty ∧ X.PP w B'ᶜ ⊆ X.PP t Bᶜ ∧ ∀ J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → IsUnramifiedContinuousRep X w B' J ρ := by
  have ev := ((eventually_cofinite_stabilizer_fixes₂ ev_holds₂ hp hw t).and (eventually_places_over_mem_compl hp ht hw hB)).and (eventually_cofinite_ne 0)
  refine ⟨_, ⟨0, fun a => a.2 rfl⟩, fun V v => (not_not.1 v.2.2).1.2 V ⟨v.1, v.2.1, rfl⟩, fun J n ρ h => ⟨hw, ev, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun V v s a b => ?_⟩⟩
  have k := (not_not.1 v.2.2).1
  exact h.2.2.2.2.2.2 V (k.2 V ⟨v.1, v.2.1, rfl⟩) s (mem_Fx_insert_Cs_iff.2 ⟨k.1 V ⟨v.1, v.2.1, rfl⟩ s a b, (mem_Fx_insert_Cs_iff.1 a).2⟩) b
theorem proportionality_exists_invariant_solution (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) {c : AnnulusChart X} (M : CompletedChartRing c) {z r : Qb p} (g : c.g = Polynomial.X) (e : t = X.c z + X.c r * c.τ 0) (y : c.Y ⊆ X.PP t Bᶜ) :
    ∃ (f u : M.A) (T : Set X.Ω), T.Finite ∧ (∀ W : c.Y, M.e W f = ((X.ev W t - z : Qb p) : ℂ_[p]) * cr X t 1 l W) ∧
      ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → s • f = f ∧ M.k (l s) + s • u = u + (c.κ s : ℚ_[p]) • f := by
  obtain ⟨r0, -, y1, -, hg⟩ := (circle_charts_with_derivation_of_base padicSimpson_w0 p X hp t h.1).2.2 c z r g e
  obtain ⟨d, η, S, fS, n1, k⟩ := exists_unit_solvesRepEquation_near_one padicSimpson_areEdgeRepresentatives he_holds₂ hp h M e (Y0_subset_Y.trans y)
  obtain ⟨T, u, fT, k1⟩ := exists_additive_solution_on_fixer ex_holds₂ (operatorCanonicalOnCircle_of_hypothesis padicSimpson_w0) hp g fS k (n1 1 1) rfl
  refine ⟨_, u, T, fT, fun W => ?_, k1⟩
  have a0 : X.ev W t - z ≠ 0 := norm_ne_zero_iff.1 (((y1.le W.2).2.2).trans_ne (norm_ne_zero_iff.2 r0))
  have q : cr X t 1 l W = ((X.ev W t - z : Qb p) : ℂ_[p])⁻¹ * M.e W ((d.1 * η * d⁻¹.1) 0 1) :=
    (congrFun (congrFun (hu_eq padicSimpson_w0 padicSimpson_areEdgeRepresentatives he_holds₂ (circle_charts_with_derivation_of_base padicSimpson_w0) (restriction_to_small_circles_of_base padicSimpson_w0 padicSimpson_areEdgeRepresentatives dl_holds₂) (operatorCanonicalOnCircle_of_hypothesis padicSimpson_w0) hp h (y W.2) (hg M _ _ W _ (hd_of_solvesRepEquation a0 fS k))) 0) 1).symm
  exact ((inv_mul_eq_iff_eq_mul₀ ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 a0)).1 q.symm)
theorem eq_zero_of_smul_eq_add_kappa_smul {c : AnnulusChart X} {M : CompletedChartRing c} (g : c.g = Polynomial.X) {S : Set X.Ω} (fS : S.Finite) {a β : M.A}
    (h : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) → s • β = β ∧ s • a = a + (c.κ s : ℚ_[p]) • β) : β = 0 := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨y, y0, hy⟩ := NormedField.exists_norm_lt ℂ_[p] (show 0 < (p : ℝ)⁻¹ / (‖β‖ + 1) by positivity)
  have n : ‖M.k y * β‖ ≤ (p : ℝ)⁻¹ := (norm_mul_le _ _).trans ((mul_le_mul ((M.k_norm y).trans hy.le) (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (by positivity)).trans_eq
    (div_mul_cancel₀ _ (by positivity)))
  have k := (operatorCanonicalOnCircle_of_hypothesis padicSimpson_w0 p X hp c M 2 1 !![0, -(M.k y * β); 0, 0] 0 !![M.k y * a; 1] S g fS fun s hs => by
    have cs := fixerSolution_k M (Fx_antitone Set.subset_union_right hs) y
    obtain ⟨h1, h2⟩ := h s hs
    refine ⟨?_, Matrix.map_zero _ (smul_zero s), ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [cs, h1]
    · rw [smul_zero, exp_zero, matrix_exp_eq_one_add_of_mul_self_eq_zero₂ ex_holds₂ hp (chart_ring_norm_one_le_one M)]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, cs, h2, mul_add]
      · intro i j
        have : ‖(c.κ s : ℚ_[p]) • (M.k y * β)‖ ≤ (p : ℝ)⁻¹ := (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (c.κ s).2).trans n)
        fin_cases i <;> fin_cases j <;> simp [this]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]).1
  have k1 : M.k y * β = 0 := by simpa [Matrix.mul_apply] using congrFun (congrFun k 0) 0
  exact ((Ne.isUnit (norm_pos_iff.1 y0)).map M.k).mul_right_eq_zero.1 k1
theorem form_cross_sub_eq_zero_at_place (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (h' : IsUnramifiedContinuousRep X t B J fun s => !![1, l' s; 0, 1]) (k : IsUnramifiedContinuousRep X w B' J fun s => !![1, l s; 0, 1]) (k' : IsUnramifiedContinuousRep X w B' J fun s => !![1, l' s; 0, 1])
    {c c' : AnnulusChart X} {a a' b b' : Qb p} (g : c.g = Polynomial.X) (g' : c'.g = Polynomial.X) (e1 : t = X.c a + X.c b * c.τ 0) (e2 : w = X.c a' + X.c b' * c'.τ 0) (i1 : c.Y ⊆ X.PP t Bᶜ) (i2 : c'.Y ⊆ X.PP w B'ᶜ)
    (i : c.Y ⊆ c'.Y) (om : c'.UnramifiedElements ⊆ c.UnramifiedElements) {V} (vc : V ∈ c.Y) (m1 : X.ev V t - a ≠ 0) (m2 : X.ev V w - a' ≠ 0) :
    cr X t 1 l V * cr X w 1 l' V - cr X t 1 l' V * cr X w 1 l V = 0 ∧ ((∀ W ∈ X.PP w B'ᶜ, cr X w 1 l W = 0) → cr X t 1 l V = 0) := by
  obtain ⟨M⟩ := mo_holds₂ p X hp c
  obtain ⟨M'⟩ := mo_holds₂ p X hp c'
  obtain ⟨r, r1, -, -, r2, r3, r4⟩ := re_res c' c M' M i om
  obtain ⟨f1, u1, T1, t1, a1, s1⟩ := proportionality_exists_invariant_solution hp h M g e1 i1
  obtain ⟨f2, u2, T2, t2, a2, s2⟩ := proportionality_exists_invariant_solution hp h' M g e1 i1
  obtain ⟨f3, u3, T3, t3, a3, s3⟩ := proportionality_exists_invariant_solution hp k M' g' e2 i2
  obtain ⟨f4, u4, T4, t4, a4, s4⟩ := proportionality_exists_invariant_solution hp k' M' g' e2 i2
  have key : ∀ x x' : M'.A, (∀ s : c'.G, s.1 ∈ X.PointwiseFixingSubgroup (T3 ∪ T4 ∪ X.ConstantField₃) → s • x = x ∧ s • x' = x') → x * f3 = x' * f4 → r x * f1 - r x' * f2 = 0 := fun x x' hx q =>
    eq_zero_of_smul_eq_add_kappa_smul hp g (S := T1 ∪ T2 ∪ T3 ∪ T4 ∪ {c'.τ 0}) ((((t1.union t2).union t3).union t4).union (Set.finite_singleton _)) (a := r x * (u1 - r u3) - r x' * (u2 - r u4)) fun s hs => by
      let s' : c'.G := ⟨s.1, Fx_antitone (by grind) hs⟩
      obtain ⟨b1, c1⟩ := s1 s (hu_sub (by grind) hs)
      obtain ⟨b2, c2⟩ := s2 s (hu_sub (by grind) hs)
      have c3 := congrArg r (s3 s' (hu_sub (by grind) hs)).2
      have c4 := congrArg r (s4 s' (hu_sub (by grind) hs)).2
      obtain ⟨x1, x2⟩ := hx s' (hu_sub (by grind) hs)
      have q' := congrArg r q
      rw [map_add, map_add, r2, r3 s' s rfl, r4, Algebra.smul_def] at c3 c4
      simp only [smul_sub, smul_mul', ← r3 s' s rfl x, ← r3 s' s rfl x', x1, x2, b1, b2, Algebra.smul_def, map_mul, true_and] at c1 c2 q' ⊢
      linear_combination r x * (c1 - c3) - r x' * (c2 - c4) - algebraMap ℚ_[p] M.A (c'.κ s') * q'
  have n1 : ((X.ev V t - a : Qb p) : ℂ_[p]) ≠ 0 := (map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 m1
  have n2 : ((X.ev V w - a' : Qb p) : ℂ_[p]) ≠ 0 := (map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 m2
  refine ⟨?_, fun o => ?_⟩
  · have := congrArg (M.e ⟨V, vc⟩) (key f4 f3 (fun s hs => ⟨(s4 s (hu_sub (by grind) hs)).1, (s3 s (hu_sub (by grind) hs)).1⟩) (mul_comm _ _))
    rw [RingHom.map_zero, map_sub, map_mul, map_mul, r1, r1, a1, a2, a3, a4] at this
    exact det_eq_zero_of_scaled_det_eq_zero n1 n2 this
  · have := congrArg (M.e ⟨V, vc⟩) (key 1 0 (fun s _ => ⟨map_one (MulSemiringAction.toRingHom _ _ s), map_zero (MulSemiringAction.toRingHom _ _ s)⟩) (M'.inj fun W => by rw [one_mul, zero_mul, RingHom.map_zero, a3, o _ (i2 W.2), mul_zero]))
    rw [r.map_one, r.map_zero, RingHom.map_zero, one_mul, zero_mul, sub_zero, a1] at this
    exact (mul_eq_zero.1 this).resolve_left n1
theorem infinite_setOf_form_cross_sub_eq_zero (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (h' : IsUnramifiedContinuousRep X t B J fun s => !![1, l' s; 0, 1]) (k : IsUnramifiedContinuousRep X w B' J fun s => !![1, l s; 0, 1]) (k' : IsUnramifiedContinuousRep X w B' J fun s => !![1, l' s; 0, 1])
    (hJ : ∀ s ∈ J, s w = w) {a : Qb p} {f : X.Ω} (e : w = (t - X.c a)⁻¹ + f) (hf : ∀ V ∈ X.PP t {a}, f ∈ V) :
    {z | ∃ V ∈ X.PP t {z}, (V ∈ X.PP t Bᶜ ∧ V ∈ X.PP w B'ᶜ) ∧ cr X t 1 l V * cr X w 1 l' V - cr X t 1 l' V * cr X w 1 l V = 0 ∧ ((∀ W ∈ X.PP w B'ᶜ, cr X w 1 l W = 0) → cr X t 1 l V = 0)}.Infinite := by
  have ne := fun z => (((ev_holds₂ p X hp).2 t h.1).2.1 z).1
  obtain ⟨V0, v0⟩ := ne a
  have ta : ∀ {z}, ∀ V ∈ X.PP t {z}, t - X.c a ∈ V ∧ X.ev V (t - X.c a) = z - a := fun V v =>
    ⟨sub_mem v.2.1 (c_mem_valuationSubring v.1 a), by rw [place_ev_sub v.1 v.2.1 (c_mem_valuationSubring v.1 a), placeValue_const v.1, v.2.2]⟩
  have E1 := eventually_norm_lt_one_of_vanishing_on_fibre h.1 v0.1 v0.2.1 (f := (t - X.c a) * f) fun s hs => by
    have m : s f ∈ V0 := by simpa [mem_smul_valuationSubring_iff_inv_apply_mem] using hf _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem hs) v0)
    rw [map_mul, map_sub, (mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2, place_ev_mul v0.1 (ta _ v0).1 m, (ta _ v0).2, sub_self, zero_mul]
    exact ⟨mul_mem (ta _ v0).1 m, rfl⟩
  rw [show X.ev V0 t = a from v0.2.2] at E1
  have E2 : ∀ᶠ z in 𝓝 a, ∀ b ∈ B', ‖b‖ * ‖z - a‖ < 1 := (eventually_all_finite k.2.1).2 fun b _ =>
    (show ContinuousAt (fun z => ‖b‖ * ‖z - a‖) a by fun_prop).eventually_lt continuousAt_const (by simp)
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.1 (E1.and (E2.and ((h.2.1.subset (Set.sdiff_subset (t := {a}))).isClosed.isOpen_compl.mem_nhds (by simp))))
  refine ((infinite_of_mem_nhds a (Metric.ball_mem_nhds a d0)).sdiff (Set.finite_singleton a)).mono fun z hz => ?_
  obtain ⟨V, v⟩ := ne z
  have r0 : z - a ≠ 0 := sub_ne_zero.2 hz.2
  obtain ⟨c, g, e1⟩ := (circle_charts_with_derivation_of_base padicSimpson_w0 p X hp t h.1).2.1 a _ r0
  obtain ⟨c', g', e2⟩ := (circle_charts_with_derivation_of_base padicSimpson_w0 p X hp w k.1).2.1 0 _ (inv_ne_zero r0)
  obtain ⟨-, y0, y, gc, -⟩ := (circle_charts_with_derivation_of_base padicSimpson_w0 p X hp t h.1).2.2 c _ _ g e1
  obtain ⟨-, y0', y', gc', -⟩ := (circle_charts_with_derivation_of_base padicSimpson_w0 p X hp w k.1).2.2 c' _ _ g' e2
  have H : ∀ W ∈ c.Y, X.ev W t ≠ a ∧ dist (X.ev W t) a < δ := fun W m => by
    have : ‖X.ev W t - a‖ = ‖z - a‖ := (y.le m).2.2
    exact ⟨fun q => r0 (by simpa [q] using this.symm), by rw [dist_eq_norm, this, ← dist_eq_norm]; exact hz.1⟩
  have i1 : c.Y ⊆ X.PP t Bᶜ := fun W m => ⟨m.1, (y.le m).2.1, fun o => (hδ (H W m).2).2.2 ⟨o, (H W m).1⟩⟩
  have i2 : c'.Y ⊆ X.PP w B'ᶜ := fun W m => ⟨m.1, (y'.le m).2.1, fun o => ((hδ hz.1).2.1 _ o).ne (by
    rw [show ‖X.ev W w‖ = ‖(z - a)⁻¹‖ by simpa using (y'.le m).2.2, ← norm_mul, inv_mul_cancel₀ r0, norm_one])⟩
  have i : c.Y ⊆ c'.Y := fun W m => by
    have m' : W ∈ X.PP t {X.ev W t} := ⟨m.1, (y.le m).2.1, rfl⟩
    obtain ⟨b1, b2⟩ := (hδ (H W m).2).1 W m'
    obtain ⟨b3, b4⟩ := ta W m'
    have n : X.ev W (t - X.c a) ≠ 0 := b4 ▸ sub_ne_zero.2 (H W m).1
    obtain ⟨b5, b6⟩ := div_mem_and_ev_div m.1 (add_mem (one_mem W) b1) b3 n
    have : t - X.c a ≠ 0 := fun q => n (q ▸ place_ev_zero m.1)
    rw [show (1 + (t - X.c a) * f) / (t - X.c a) = w by rw [e]; field_simp] at b5 b6
    refine y'.ge ⟨m.1, b5, ?_⟩
    change ‖_ - 0‖ = _
    rw [sub_zero, b6, norm_div, place_ev_add m.1 (one_mem W) b1, placeValue_one m.1, b4, (y.le m).2.2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact b2.ne'),
      norm_one, max_eq_left b2.le, one_div, norm_inv]
  have vc : V ∈ c.Y := y.ge ⟨v.1, v.2.1, by rw [v.2.2]; rfl⟩
  refine ⟨V, v, ⟨i1 vc, i2 (i vc)⟩, form_cross_sub_eq_zero_at_place hp h h' k k' g g' e1 e2 i1 i2 i ?_ vc (sub_ne_zero.2 (H V vc).1) (norm_ne_zero_iff.1 ((y'.le (i vc)).2.2.trans_ne (by simpa using r0)))⟩
  exact fun x o W m s hs q => o W (y0'.ge (i (Y0_subset_Y m))) s (by
    rw [← fixer_insert_eq_of_affine_or_inverse_parameter k.1 c' ⟨_, _, .inl e2⟩]
    rw [← fixer_insert_eq_of_affine_or_inverse_parameter h.1 c ⟨_, _, .inl e1⟩] at hs
    exact mem_Fx_insert_Cs_iff.2 ⟨hJ s (h.2.2.2.2.2.2 W (i1 (Y0_subset_Y m)) s hs q).1, (mem_Fx_insert_Cs_iff.1 hs).2⟩) q
omit hp
def isSumOfValuesOn (S : Set X.ValuationRings) (φ : X.ValuationRings → ℂ_[p]) : Prop := ∃ (I : Type) (_ : Fintype I) (a : I → ℂ_[p]) (G : I → X.Ω), ∀ V ∈ S, IsPlaceTrivialOnConstants ℚ_[p] V ∧ (∀ i, G i ∈ V) ∧ φ V = ∑ i, a i * X.ev V (G i)
variable {S S' : Set X.ValuationRings} {φ φ' : X.ValuationRings → ℂ_[p]}
theorem isSumOfValuesOn_mul (h : isSumOfValuesOn S φ) (h' : isSumOfValuesOn S' φ') : isSumOfValuesOn (S ∩ S') fun V => φ V * φ' V := by
  obtain ⟨I, _, a, G, h⟩ := h
  obtain ⟨I', _, a', G', h'⟩ := h'
  refine ⟨I × I', inferInstance, fun i => a i.1 * a' i.2, fun i => G i.1 * G' i.2, fun V v => ?_⟩
  obtain ⟨o, b, c⟩ := h V v.1
  obtain ⟨-, b', c'⟩ := h' V v.2
  refine ⟨o, fun i => mul_mem (b _) (b' _), ?_⟩
  simp only [c, c', Fintype.sum_prod_type, Finset.sum_mul_sum, place_ev_mul o (b _) (b' _), PadicComplex.coe_eq, map_mul, mul_mul_mul_comm]
theorem isSumOfValuesOn_sub (h : isSumOfValuesOn S φ) (h' : isSumOfValuesOn S φ') : isSumOfValuesOn S fun V => φ V - φ' V := by
  obtain ⟨I, _, a, G, h⟩ := h
  obtain ⟨I', _, a', G', h'⟩ := h'
  refine ⟨I ⊕ I', inferInstance, Sum.elim a (-a'), Sum.elim G G', fun V v => ⟨(h V v).1, fun i => i.rec (h V v).2.1 (h' V v).2.1, ?_⟩⟩
  simp [(h V v).2.2, (h' V v).2.2, sub_eq_add_neg]
include hp
theorem eq_zero_of_isSumOfValuesOn_of_infinite (ht : Transcendental (Qb p) t) (h : isSumOfValuesOn S φ) (hi : {z | ∃ V ∈ X.PP t {z}, V ∈ S ∧ φ V = 0}.Infinite) : ∀ V ∈ S, φ V = 0 := by
  obtain ⟨I, _, a, G, h⟩ := h
  intro V v
  refine (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun l => ?_
  have e : ∀ W ∈ S, l (φ W) = X.ev W (∑ i, X.c (l (a i)) * G i) := fun W m => by
    obtain ⟨o, b, c⟩ := h W m
    rw [c, map_sum, place_ev_sum o _ _ fun i _ => mul_mem (c_mem_valuationSubring o _) (b i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [place_ev_c_mul o _ (b i), PadicComplex.coe_eq, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  by_cases z : ∑ i, X.c (l (a i)) * G i = 0
  · rw [e V v, z, place_ev_zero (h V v).1]
  · refine (hi ((((ev_holds₂ p X hp).2 t ht).2.2 _ z).subset ?_)).elim
    rintro _ ⟨W, o, m, w⟩ k
    exact ((valuation_eq_one_iff_mem_and_ev_ne_zero o.1).1 (k W o)).2 (by rw [← e W m, w, map_zero])
theorem isSumOfValuesOn_cr_of_unipotent (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) (n : B.Nonempty) : isSumOfValuesOn (X.PP t Bᶜ) (cr X t 1 l) :=
  let ⟨_, a, G, b, e, _⟩ := hv_holds₂ p X hp t B _ l h hJ n
  ⟨_, inferInstance, a, G, fun V v => ⟨v.1, fun i => (b i).2.1 V v, e V v⟩⟩
theorem form_cross_sub_eq_zero_and_vanishing (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (h' : IsUnramifiedContinuousRep X t B J fun s => !![1, l' s; 0, 1]) (k : IsUnramifiedContinuousRep X w B' J fun s => !![1, l s; 0, 1]) (k' : IsUnramifiedContinuousRep X w B' J fun s => !![1, l' s; 0, 1])
    (jt : J ≤ X.PointwiseFixingSubgroup {t}) (jw : J ≤ X.PointwiseFixingSubgroup {w}) (n : B.Nonempty) (n' : B'.Nonempty) {a : Qb p} {f : X.Ω} (e : w = (t - X.c a)⁻¹ + f) (hf : ∀ V ∈ X.PP t {a}, f ∈ V) :
    ∀ V ∈ X.PP t Bᶜ, (V ∈ X.PP w B'ᶜ → cr X t 1 l V * cr X w 1 l' V - cr X t 1 l' V * cr X w 1 l V = 0) ∧ ((∀ W ∈ X.PP w B'ᶜ, cr X w 1 l W = 0) → cr X t 1 l V = 0) :=
  have L := infinite_setOf_form_cross_sub_eq_zero hp h h' k k' (fun _ m => mem_Fx_iff_forall_apply_eq.1 (jw m) _ rfl) e hf
  fun V v => ⟨fun v' => eq_zero_of_isSumOfValuesOn_of_infinite hp h.1 (isSumOfValuesOn_sub (isSumOfValuesOn_mul (isSumOfValuesOn_cr_of_unipotent hp h jt n) (isSumOfValuesOn_cr_of_unipotent hp k' jw n')) (isSumOfValuesOn_mul (isSumOfValuesOn_cr_of_unipotent hp h' jt n) (isSumOfValuesOn_cr_of_unipotent hp k jw n')))
    (L.mono fun _ e => e.imp fun _ e => ⟨e.1, e.2.1, e.2.2.1⟩) V ⟨v, v'⟩, fun o => eq_zero_of_isSumOfValuesOn_of_infinite hp h.1 (isSumOfValuesOn_cr_of_unipotent hp h jt n) (L.mono fun _ e => e.imp fun _ e => ⟨e.1, e.2.1.1, e.2.2.2 o⟩) V v⟩
theorem forms_proportional_two_parameters (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (h' : IsUnramifiedContinuousRep X t B J fun s => !![1, l' s; 0, 1]) (k : IsUnramifiedContinuousRep X w B' J fun s => !![1, l s; 0, 1]) (k' : IsUnramifiedContinuousRep X w B' J fun s => !![1, l' s; 0, 1])
    (jt : J ≤ X.PointwiseFixingSubgroup {t}) (jw : J ≤ X.PointwiseFixingSubgroup {w}) (n : B.Nonempty) (n' : B'.Nonempty) :
    ∀ V ∈ X.PP t Bᶜ, V ∈ X.PP w B'ᶜ → cr X t 1 l V * cr X w 1 l' V = cr X t 1 l' V * cr X w 1 l V := by
  obtain ⟨a, ha⟩ := (eventually_places_over_mem_compl hp k.1 h.1 (Set.finite_singleton 0)).exists
  have iv : ∀ {x : X.Ω} {b} {V : X.ValuationRings}, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ X.PP x {b} → (x - X.c b)⁻¹ ∈ V := fun v o => by
    by_contra q
    exact o ⟨v, (mem_and_ev_eq_iff_valuation_sub_c_lt_one v).2 (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr q))⟩
  have f1 : ∀ V ∈ X.PP t {a}, (w - X.c 0)⁻¹ ∈ V := fun V v => iv v.1 fun o => (ha V v).2.2 o.2.2
  have f2 : ∀ V ∈ X.PP w {0}, (t - X.c a)⁻¹ ∈ V := fun V v => iv v.1 fun o => (ha V o).2.2 v.2.2
  have tu : Transcendental (Qb p) ((t - X.c a)⁻¹ + (w - X.c 0)⁻¹) := fun q => by
    obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 t h.1).2.1 a).1
    refine (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((mem_and_ev_eq_iff_valuation_sub_c_lt_one v.1).1 v.2)).elim (fun e => h.1 (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, (sub_eq_zero.1 e).symm⟩)) fun o => o ?_
    simpa using sub_mem ((Pl_Qb_iff_Pl_padic.2 v.1).2 _ q) (f1 V v)
  obtain ⟨D, d, -, hD⟩ := exists_Rc_change_of_parameter hp h.1 tu h.2.1
  have ju : J ≤ X.PointwiseFixingSubgroup {(t - X.c a)⁻¹ + (w - X.c 0)⁻¹} := fun s m => mem_Fx_iff_forall_apply_eq.2 fun x o => by
    rw [o, map_add, map_inv₀, map_inv₀, map_sub, map_sub, mem_Fx_iff_forall_apply_eq.1 (jt m) t rfl, mem_Fx_iff_forall_apply_eq.1 (jw m) w rfl, mem_Fx_iff_forall_apply_eq.1 (h.2.2.1 m) _ ⟨a, rfl⟩, mem_Fx_iff_forall_apply_eq.1 (h.2.2.1 m) _ ⟨0, rfl⟩]
  have L := form_cross_sub_eq_zero_and_vanishing hp h h' (hD _ _ _ h) (hD _ _ _ h') jt ju n d rfl f1
  have L' := form_cross_sub_eq_zero_and_vanishing hp k k' (hD _ _ _ h) (hD _ _ _ h') jw ju n' d (add_comm _ _) f2
  intro V v v'
  generalize (t - X.c a)⁻¹ + (w - X.c 0)⁻¹ = u at tu hD ju L L'
  by_cases o : ∀ W ∈ X.PP u Dᶜ, cr X u 1 l W = 0
  · rw [(L V v).2 o, (L' V v').2 o, zero_mul, mul_zero]
  have fi := Set.not_infinite.1 (mt (eq_zero_of_isSumOfValuesOn_of_infinite hp tu (isSumOfValuesOn_cr_of_unipotent hp (hD _ _ _ h) ju d)) o)
  refine sub_eq_zero.1 (eq_zero_of_isSumOfValuesOn_of_infinite hp tu (isSumOfValuesOn_sub (isSumOfValuesOn_mul (isSumOfValuesOn_cr_of_unipotent hp h jt n) (isSumOfValuesOn_cr_of_unipotent hp k' jw n')) (isSumOfValuesOn_mul (isSumOfValuesOn_cr_of_unipotent hp h' jt n) (isSumOfValuesOn_cr_of_unipotent hp k jw n'))) (Set.infinite_of_finite_compl ?_) V ⟨v, v'⟩)
  change ∀ᶠ z in cofinite, _
  filter_upwards [eventually_places_over_mem_compl hp h.1 tu h.2.1, eventually_places_over_mem_compl hp k.1 tu k.2.1, eventually_places_over_mem_compl hp tu tu (hD _ _ _ h).2.1, fi.compl_mem_cofinite] with z a1 a2 a3 a4
  obtain ⟨W, m⟩ := (((ev_holds₂ p X hp).2 _ tu).2.1 z).1
  exact ⟨W, m, ⟨a1 W m, a2 W m⟩, det_eq_zero_of_rows_proportional (fun q => a4 ⟨W, m, a3 W m, q⟩) ((L W (a1 W m)).1 (a3 W m)) ((L' W (a2 W m)).1 (a3 W m))⟩
end ProPGrothendieck.HyperbolicCurves

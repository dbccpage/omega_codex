import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.BoundedRationalFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology NNReal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X) {f : X.Ω}
theorem valuation_le_of_integer_le_of_const_eq {u w : Valuation X.Ω ℝ≥0} (a : ∀ a, u (X.c a) = ‖a‖₊) (b : ∀ a, w (X.c a) = ‖a‖₊) (h : ∀ x, u x ≤ 1 → w x ≤ 1) (x : X.Ω) : w x ≤ u x := by
  by_contra l
  rw [not_le] at l
  have x0 : u x ≠ 0 := fun e => by simp [(map_eq_zero u).1 e] at l
  obtain ⟨π, q⟩ := NormedField.exists_one_lt_norm (Qb p)
  have q' : 1 < ‖π‖₊ := q
  have q0 := (one_pos.trans q').ne'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖π‖₊ ((one_lt_div₀ (pos_of_ne_zero x0)).2 l)
  obtain ⟨m, k, k'⟩ := exists_mem_Ioc_zpow (pow_pos (pos_of_ne_zero x0) n) q'
  have := h (x ^ n / X.c π ^ (m + 1))
  simp only [map_div₀, map_pow, map_zpow₀, a, b, div_le_one₀ (zpow_pos (pos_of_ne_zero q0) _)] at this
  have e := this k'
  rw [div_pow, lt_div_iff₀ (pow_pos (pos_of_ne_zero x0) n)] at hn
  rw [zpow_add_one₀ q0, mul_comm] at e
  exact (e.trans_lt ((mul_le_mul_right k.le _).trans_lt hn)).false
theorem valuation_coord_eq_radius {w : Valuation X.Ω ℝ≥0} {t : X.Ω} {ρ : ℝ≥0} (h : ∀ a, w (t - X.c a) = max ρ ‖a‖₊) : w t = ρ := by simpa using h 0
theorem eventually_mem_adjoin_tau {x : X.Ω} (h : x ∈ adjoin (Qb p) (Set.range c.τ)) : ∀ᶠ j in atTop, x ∈ (Qb p)⟮c.τ j⟯ := by
  induction h using adjoin_induction with
  | mem x h =>
    obtain ⟨m, rfl⟩ := h
    refine eventually_atTop.2 ⟨m, fun j l => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    exact tau_add_pow_prime_pow_eq_tau c m k ▸ pow_mem (mem_adjoin_simple_self _ _) _
  | algebraMap x => exact .of_forall fun _ => IntermediateField.algebraMap_mem _ x
  | add x y _ _ h k => exact (h.and k).mono fun _ u => add_mem u.1 u.2
  | inv x _ h => exact h.mono fun _ => inv_mem
  | mul x y _ _ h k => exact (h.and k).mono fun _ u => mul_mem u.1 u.2
theorem exists_conj_valuation_of_same_end (ku : ∀ j, ∃ c' : AnnulusChart X, c'.τ 0 = c.τ j ∧ c'.LiesOverEnd = c.LiesOverEnd) {w w' : Valuation X.Ω ℝ≥0} (h : c.LiesOverEnd w) (h' : c.LiesOverEnd w') (e : w (c.τ 0) = w' (c.τ 0)) :
    ∃ s ∈ c.GeometricTowerGroup, ∀ f, w' f = w (s f) := by
  let F := adjoin (Qb p) (Set.range c.τ)
  have ag : ∀ x ∈ F, w x = w' x := fun x m => by
    obtain ⟨j, m⟩ := (eventually_mem_adjoin_tau c m).exists
    obtain ⟨c', r, k⟩ := ku j
    rw [← k] at h h'
    obtain ⟨a, b, b0, -, g⟩ := h
    obtain ⟨a', b', -, -, g'⟩ := h'
    have : ‖b'‖₊ = ‖b‖₊ := by
      rw [← tau_add_pow_prime_pow_eq_tau c 0 j, map_pow, map_pow, zero_add, ← r, valuation_coord_eq_radius g, valuation_coord_eq_radius g'] at e
      exact (pow_left_injective (pow_ne_zero j (Fact.out : p.Prime).ne_zero) e).symm
    obtain ⟨G, -, u⟩ := exists_generic_value_eq_gauss_valuation c'.tr (r ▸ m) (nnnorm_ne_zero_iff.2 b0)
    rw [u w a g, u w' a' (this ▸ g')]
  have le : (Qb p)⟮c.τ 0⟯ ≤ F := adjoin.mono _ _ _ (by simp)
  have al : Algebra.IsAlgebraic F X.Ω := ⟨fun x => ((isAlgebraic_adjoin_transcendental c.tr).1 x).ringHom_of_comp_eq (inclusion le).toRingHom (RingHom.id _) (inclusion le).injective rfl⟩
  have : IsAlgClosure F X.Ω := ⟨inferInstance, al⟩
  have : IsGalois F X.Ω := {}
  obtain ⟨g, k⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := F) w'.valuationSubring w.valuationSubring (by
    ext x; simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]; exact (ag x x.2 ▸ Iff.rfl : w' x ≤ 1 ↔ w x ≤ 1))
  have gc : ∀ a, g (X.c a) = X.c a := fun a => g.commutes (algebraMap (Qb p) _ a)
  have a : ∀ a, w.comap (g : X.Ω →+* X.Ω) (X.c a) = ‖a‖₊ := fun a => (congrArg w (gc a)).trans (h.1 a)
  refine ⟨(g.restrictScalars (Qb p)).restrictScalars ℚ_[p], mem_Fx_iff_forall_apply_eq.2 ?_, fun f => (valuation_le_of_integer_le_of_const_eq a h'.1 (fun x => (k x).1) f).antisymm (valuation_le_of_integer_le_of_const_eq h'.1 a (fun x => (k x).2) f)⟩
  rintro _ (m | ⟨a, rfl⟩)
  · exact g.commutes ⟨_, subset_adjoin _ _ m⟩
  · exact gc a
theorem sz_bd : IsSizePredicate fun f (M : ℝ≥0) => c.Bd f M := ⟨fun M => chart_Bd_zero M.2, chart_Bd_one, chart_Bd_neg chart_Bd_one, chart_Bd_add, chart_Bd_mul⟩
theorem inv_smul_mem_placesOver {t : X.Ω} {Z : Set (Qb p)} {V : X.ValuationRings} {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (h : V ∈ X.PP t Z) :
    s⁻¹ • V ∈ X.PP t Z ∧ (f ∈ s⁻¹ • V → s f ∈ V ∧ X.ev V (s f) = X.ev (s⁻¹ • V) f) := by
  have k := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem hs) h
  refine ⟨k, fun m => ?_⟩
  have e := ev_smul_apply_of_fixes_c k.1 (mem_Fx_insert_Cs_iff.1 hs).2 m
  have r := (apply_mem_smul_valuationSubring_iff (s := s)).2 m
  rw [smul_inv_smul] at e r
  exact ⟨r, e⟩
theorem gm_of_ev_ku_lp : PlaceValuesAndConjugacy → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ := by
  intro ev ku _ p _ X hp c
  obtain ⟨-, ne, un⟩ := (ev p X hp).2 _ c.tr
  replace ne := fun z => (ne z).1
  have ex : ∀ b ∈ c.chartEndRadii, ∃ w : Valuation X.Ω ℝ≥0, (∀ a, w (X.c a) = ‖a‖₊) ∧ ∀ a, w (c.τ 0 - X.c a) = max ‖b‖₊ ‖a‖₊ := fun b m =>
    have := circleGenericPlacesFilter_ne ne m.1
    exists_valuation_over_circle c.tr (nnnorm_ne_zero_iff.2 m.1)
  have o : (1 : Qb p) ∈ c.chartEndRadii := ⟨one_ne_zero, .inl rfl⟩
  refine (fun h => ⟨h, fun f k => ?ga, fun w w' => exists_conj_valuation_of_same_end c fun j => ?gb⟩ : _ → _) fun f M => ?_
  case ga =>
    obtain ⟨w, a, b⟩ := ex 1 o
    simpa using ((h f 0).1.1 k).2 w ⟨a, 1, o.1, o.2, b⟩
  case gb =>
    obtain ⟨c', a, -, -, -, -, b⟩ := (ku p X hp c).2.2.2 j
    exact ⟨c', by simpa using a 0, b⟩
  obtain ⟨C, n, a, hC, k, e, up⟩ := exists_equation_isSizePredicate_coeff c.tr f
  have dn : ∀ N : ℝ≥0, (∀ i < n, c.Bd (a i) (N ^ (n - i) : ℝ≥0)) → c.Bd f N := fun N h V v => root_mem_place_and_value_le v.1 e fun i l => h i l V v
  choose G hG wG using fun (b : c.chartEndRadii) i => exists_generic_value_eq_gauss_valuation c.tr (k i) (nnnorm_ne_zero_iff.2 b.2.1)
  have mp : ∀ N : ℝ≥0, (∀ V ∈ c.Y, f ∈ V) → (∀ b, ∀ i < n, G b i ≤ N ^ (n - i)) → c.Bd f N := fun N y h => dn N fun i l => chart_maximumPrinciple_rationalFunction c ne (k i)
    (fun V v => up _ 1 (isSizePredicate_mem_place V) (fun s m => ((inv_smul_mem_placesOver m v).2 (y _ (inv_smul_mem_placesOver (f := f) m v).1)).1) i l) fun b m => (hG ⟨b, m⟩ i).mono fun V u => u.2.trans_le (h _ i l)
  have gp : ∀ b : c.chartEndRadii, ∃ V ∈ c.Y0, ∀ i < n, ‖X.ev V (a i)‖₊ = G b i := fun b => by
    have := circleGenericPlacesFilter_ne ne b.2.1
    obtain ⟨V, u, r⟩ := ((circleGenericPlacesFilter_y c b.2 0).and (((Finset.range n).eventually_all).2 fun i _ => hG b i)).exists
    exact ⟨V, u.1, fun i l => (r i (Finset.mem_range.2 l)).2⟩
  choose W y0 hW using gp
  refine ⟨⟨fun h => ⟨fun V v => (h V v).1, fun w ⟨u, b, b0, b1, g⟩ => valuation_root_le_of_coeff_le w e fun i l => ?_⟩, fun h => mp M h.1 fun b i l => ?_⟩, fun h => dn M fun i l => Bd_of_rational_of_eventually_bounded c ne (k i) ?_, fun h => ?_⟩
  · rw [wG ⟨b, b0, b1⟩ i w u g, ← hW _ i l]
    exact (up _ M (sz_bd c) (fun s m => Bd_apply_of_mem_G (mem_chartGroup_iff_fixes_coord.2 (mem_Fx_insert_Cs_iff.1 m).1) h) i l _ (Y0_subset_Y (y0 _))).2
  · obtain ⟨w, u, g⟩ := ex b b.2
    rw [← wG b i w u g]
    refine up _ M (isSizePredicate_valuation w) (fun s m => h.2 (w.comap (s : X.Ω →+* X.Ω)) ⟨fun x => (congrArg w ((mem_Fx_insert_Cs_iff.1 m).2 x)).trans (u x), b, b.2.1, b.2.2, fun x => ?_⟩) i l
    rw [← g x]
    exact congrArg w (show s _ = _ by rw [map_sub, (mem_Fx_insert_Cs_iff.1 m).1, (mem_Fx_insert_Cs_iff.1 m).2])
  · have m : ∀ᶠ z in cofinite, ∀ V ∈ X.PP (c.τ 0) {z}, f ∈ V := by
      by_cases z : f = 0
      · exact .of_forall fun _ _ _ => z ▸ zero_mem _
      · exact (un f z).mono fun _ u V v => (V.valuation_le_one_iff _).1 (u V v).le
    filter_upwards [h, m] with z h m u V v
    refine up _ M (sz_at v.1) (fun s r => ?_) i l
    obtain ⟨x, y⟩ := inv_smul_mem_placesOver (f := f) r v
    exact ⟨(y (m _ x)).1, by rw [(y (m _ x)).2]; exact h u _ x⟩
  · have : Finite c.chartEndRadii := ((Set.toFinite {1, c.ϖ}).subset fun _ u => u.2).to_subtype
    have : Nonempty (c.chartEndRadii × C) := ⟨⟨1, o⟩, f, (hC f).2 ⟨1, one_mem _, rfl⟩⟩
    obtain ⟨⟨b, y, m⟩, mx⟩ := Finite.exists_max fun q : c.chartEndRadii × C => ‖X.ev (W q.1) q.2‖₊
    obtain ⟨s, r, rfl⟩ := (hC y).1 m
    obtain ⟨x, y⟩ := inv_smul_mem_placesOver (f := f) r (y0 b)
    refine ⟨_, x, (y (h _ (Y0_subset_Y x)).1).2 ▸ mp ‖X.ev (W b) (s f)‖₊ (fun V v => (h V v).1) fun b' i l => ?_⟩
    rw [← hW b' i l]
    exact (up _ _ (sz_at (y0 b').1) (fun s' r' => ⟨(Bd_apply_of_mem_G (mem_chartGroup_iff_fixes_coord.2 (mem_Fx_insert_Cs_iff.1 r').1) h _ (Y0_subset_Y (y0 b'))).1, mx ⟨b', s' f, (hC _).2 ⟨s', r', rfl⟩⟩⟩) i l).2
end ProPGrothendieck.SenTheoryCharts

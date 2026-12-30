import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.PolynomialApproximation

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t b f : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {V W : X.ValuationRings} {ρ : Qb p}
theorem Sh_and_Sp_subset_of_norm_le (h : IsSheetOverDisc X t B J V ρ b) {r : Qb p} (r0 : r ≠ 0) (l : ‖r‖ ≤ ‖ρ‖) : IsSheetOverDisc X t B J V r b ∧ PadicSimpsonCocycles.SheetPlacesOverDisc X t V r b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := by
  have s : PadicSimpsonCocycles.SheetPlacesOverDisc X t V r b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := fun W w => ⟨PP_mono (closedBall_subset_closedBall l) w.1, w.2⟩
  refine ⟨⟨r0, ⟨⟨h.2.1.1.1, h.2.1.1.2.1, mem_closedBall_self (norm_nonneg _)⟩, h.2.1.2⟩, h.2.2.1, fun z m => ?_, fun g k W w w' => h.2.2.2.2 g k W (s w) (s w')⟩, s⟩
  obtain ⟨a, ⟨W, w, e⟩, c⟩ := h.2.2.2.1 z (closedBall_subset_closedBall l m)
  exact ⟨a, ⟨W, ⟨⟨w.1.1, w.1.2.1, e ▸ m⟩, w.2⟩, e⟩, c⟩
variable (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (g : AutomorphismCondition X (· ∈ J))
include hp ht le g
theorem exists_sheet_of_unramified (fB : B.Finite) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) (vB : X.ev V t ∈ Bᶜ) (un : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ J) : ∃ r b, IsSheetOverDisc X t B J V r b := by
  have ev := ev_holds₂
  obtain ⟨S, fS, hS⟩ := g
  obtain ⟨T, fT, hJ, -⟩ := exists_finite_eq_Fx_union ev hp ht (Set.mem_insert t X.ConstantField₃) fS (U := J)
    (fun s hs => (hS s (Fx_le_Fx_of_subset (Set.union_subset Set.subset_union_right fun _ o => .inl (.inr o)) hs))) le
  obtain ⟨b, b1, b2, b3⟩ := exists_element_separating_conjugates ev hp ht v fT hJ un
  obtain ⟨C, hC, -⟩ := prod_conjugates_eq_map_minpoly ht b
  have E1 := eventually_norm_lt_one_of_vanishing_on_fibre ht v m (f := b * (b - 1)) fun s hs => by
    have k := sub_mem (b3 s hs).1 (one_mem V)
    rw [map_mul, map_sub, map_one, place_ev_mul v (b3 s hs).1 k, place_ev_sub v (b3 s hs).1 (one_mem _), placeValue_one v]
    refine ⟨mul_mem (b3 s hs).1 k, ?_⟩
    by_cases o : s ∈ J
    · rw [b1 s o, b2, sub_self, mul_zero]
    · rw [(b3 s hs).2 o, zero_mul]
  have E2 := eventually_norm_lt_one_of_vanishing_on_fibre ht v m (f := ∏ y ∈ C, (y - 1)) fun s hs => by
    have k : ∀ y ∈ C, s (y - 1) ∈ V := fun y o => by
      obtain ⟨u, a, rfl⟩ := (hC y).1 o
      rw [map_sub, map_one]; exact sub_mem (b3 _ (mul_mem hs a)).1 (one_mem _)
    rw [map_prod, place_ev_prod v _ _ k]
    refine ⟨prod_mem k, Finset.prod_eq_zero ((hC _).2 ⟨s⁻¹, inv_mem hs, rfl⟩) ?_⟩
    rw [map_sub, map_one, ← AlgEquiv.mul_apply, mul_inv_cancel, place_ev_sub v (b3 _ (one_mem _)).1 (one_mem _), placeValue_one v]
    exact sub_eq_zero.2 b2
  have E3 : ∀ y ∈ C, ∀ᶠ z in 𝓝 (X.ev V t), y ≠ b → ∀ W ∈ X.PP t {z}, b * y ∈ W ∧ ‖X.ev W (b * y)‖ < 1 := fun y o => by
    obtain ⟨u, a, rfl⟩ := (hC y).1 o
    by_cases o : u ∈ J
    · exact .of_forall fun _ h => (h (b1 u o)).elim
    refine (eventually_norm_lt_one_of_vanishing_on_fibre ht v m fun s hs => ?_).mono fun _ h _ => h
    have k := b3 _ (mul_mem hs a)
    rw [map_mul, ← AlgEquiv.mul_apply, place_ev_mul v (b3 s hs).1 k.1]
    refine ⟨mul_mem (b3 s hs).1 k.1, ?_⟩
    by_cases o' : s ∈ J
    · rw [k.2 (mt (mul_mem_cancel_left o').1 o), mul_zero]
    · rw [(b3 s hs).2 o', zero_mul]
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (E1.and (E2.and (((Finset.eventually_all _).2 E3).and (fB.isClosed.isOpen_compl.mem_nhds vB))))
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) e0
  have H := fun z (hz : z ∈ Metric.closedBall (X.ev V t) ‖r‖) => hε ((Metric.mem_closedBall.1 hz).trans_lt r1)
  have M : ∀ z ∈ Metric.closedBall (X.ev V t) ‖r‖, ∀ W ∈ X.PP t {z}, b ∈ W := fun z hz W w => by
    have := (W.valuation_le_one_iff _).2 ((H z hz).1 W w).1
    refine (W.valuation_le_one_iff _).1 (not_lt.1 fun l => this.not_gt ?_)
    rw [map_mul, W.valuation.map_sub_eq_of_lt_left (by rwa [map_one])]
    exact one_lt_mul'' l l
  have M' : ∀ z ∈ Metric.closedBall (X.ev V t) ‖r‖, ∀ W ∈ X.PP t {z}, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s⁻¹ b ∈ W ∧ X.ev (s • W) b = X.ev W (s⁻¹ b) := fun z hz W w s hs => by
    have k := mem_smul_valuationSubring_iff_inv_apply_mem.1 (M z hz _ (smul_mem_PP_of_mem_Fx_insert_Cs hs w))
    exact ⟨k, by rw [← ev_smul_apply_of_fixes_c w.1 (mem_Fx_insert_Cs_iff.1 hs).2 k, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
  refine ⟨r, b, norm_pos_iff.1 r0, ⟨⟨v, m, Metric.mem_closedBall_self r0.le⟩, by simp [b2]⟩, b1, fun z hz => ⟨(H z hz).2.2.2, ?_, fun W w => ⟨M z hz W w, ?_⟩⟩, fun s hs W w w' => ?_⟩
  · obtain ⟨W, w⟩ := (((ev p X hp).2 t ht).2.1 z).1
    have k : ∀ y ∈ C, y ∈ W := fun y o => by
      obtain ⟨u, a, rfl⟩ := (hC y).1 o
      simpa using (M' z hz W w _ (inv_mem a)).1
    have l := ((H z hz).2.1 W w).2
    rw [place_ev_prod w.1 _ _ fun y o => sub_mem (k y o) (one_mem _), norm_prod] at l
    obtain ⟨y, o, l⟩ : ∃ y ∈ C, ‖X.ev W (y - 1)‖ < 1 := by
      by_contra! q
      exact l.not_ge (Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl q)
    rw [place_ev_sub w.1 (k y o) (one_mem _), placeValue_one w.1] at l
    obtain ⟨u, a, rfl⟩ := (hC y).1 o
    have w' := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem a) w
    exact ⟨u⁻¹ • W, ⟨PP_mono (Set.singleton_subset_iff.2 hz) w', by rwa [(M' z hz W w _ (inv_mem a)).2, inv_inv]⟩, w'.2.2⟩
  · have l := ((H z hz).1 W w).2
    have k := M z hz W w
    rw [place_ev_mul w.1 k (sub_mem k (one_mem _)), place_ev_sub w.1 k (one_mem _), placeValue_one w.1, norm_mul] at l
    by_contra! q
    exact l.not_ge (one_le_mul_of_one_le_of_one_le q.1 q.2)
  · by_contra o
    have w0 : W ∈ X.PP t {X.ev W t} := ⟨w.1.1, w.1.2.1, rfl⟩
    have k := M' _ w.1.2.2 W w0 s hs
    have l := ((H _ w.1.2.2).2.2.1 _ ((hC _).2 ⟨_, inv_mem hs, rfl⟩) (fun e => by
      have := (b3 _ (inv_mem hs)).2 (mt inv_mem_iff.1 o)
      rw [e, b2] at this; exact one_ne_zero this) W w0).2
    rw [place_ev_mul w.1.1 (M _ w.1.2.2 W w0) k.1, norm_mul, ← k.2] at l
    exact l.not_ge (one_le_mul_of_one_le_of_one_le (one_le_norm_of_norm_sub_one_lt_one w.2) (one_le_norm_of_norm_sub_one_lt_one w'.2))
theorem valuation_le_valuation_sub_ev (m : W ∈ X.PP t B) (un : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • W = W → s ∈ J) {w : X.Ω} (f : ∀ s ∈ J, s w = w) (l : W.valuation w < 1) : W.valuation w ≤ W.valuation (t - X.c (X.ev W t)) := by
  obtain ⟨-, L, -, e1, e2, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 t J ht le g
  have mem : ∀ x, (∀ s ∈ J, s x = x) → x ∈ L := fun x a => by rw [← SetLike.mem_coe, e2]; exact a
  have tL : t ∈ L := mem t fun s a => (mem_Fx_insert_Cs_iff.1 (le a)).1
  obtain ⟨⟨u, hu⟩, -, q⟩ := lp_cg padicSimpson_w0 p X hp L t tL ht (e1 ▸ g) W m.1
  obtain ⟨-, q1, q2⟩ := q u hu
  have pL : t - X.c (X.ev W t) ∈ L := sub_mem tL (L.algebraMap_mem _)
  obtain ⟨k, hk⟩ := q1 _ pL (sub_const_ne_zero_of_transcendental₂ ht _)
  have lt := valuation_sub_placeValue_lt_one m.1 m.2.1
  have k0 : 0 < k := not_le.1 fun o => by
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat o
    rw [hk, zpow_neg, zpow_natCast] at lt
    have u0 : W.valuation u ≠ 0 := by simpa using (q u hu).1
    exact lt.not_ge ((one_le_inv₀ (pow_pos (zero_lt_iff.2 u0) j)).2 (pow_le_one' hu.2.1.le j))
  lift k to ℕ using k0.le
  rw [zpow_natCast] at hk
  have := ((q2 _ pL k hk).2 (by omega)).1
  rw [Subgroup.relIndex_eq_one.2] at this
  · rw [hk, ← this, pow_one]; exact hu.2.2 w (mem w f) l
  · intro s ⟨a, b⟩
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 a
    rw [map_sub, a2, sub_left_inj] at a1
    exact ⟨e1 ▸ (un s (mem_Fx_insert_Cs_iff.2 ⟨a1, a2⟩) b), b⟩
theorem exists_valuation_eq_valuation_sub_zpow (m : W ∈ X.PP t B) (un : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • W = W → s ∈ J) {y : X.Ω} (f : ∀ s ∈ J, s y = y) (y0 : y ≠ 0) : ∃ k : ℤ, W.valuation y = W.valuation (t - X.c (X.ev W t)) ^ k := by
  obtain ⟨-, L, -, e1, e2, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 t J ht le g
  have e := Set.ext_iff.1 e2
  have tL : t ∈ L := (e t).2 fun s a => (mem_Fx_insert_Cs_iff.1 (le a)).1
  exact ((lp_cg padicSimpson_w0 p X hp L t tL ht (e1 ▸ g) W m.1).2.2 (t - X.c (X.ev W t)) ⟨sub_mem tL (L.algebraMap_mem _), valuation_sub_placeValue_lt_one m.1 m.2.1, fun w a => valuation_le_valuation_sub_ev hp ht le g m un ((e w).1 a)⟩).2.1 y ((e y).2 f) y0
variable (h : IsSheetOverDisc X t B J V ρ b)
include h
omit hp le g in
theorem exists_smul_eq_of_ev_eq {U} (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) (u : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) (e : X.ev W t = X.ev U t) : ∃ s ∈ J, s • W = U := by
  obtain ⟨s, k, q⟩ := exists_smul_eq_of_mem_PP_singleton ht (V := W) (W := U) ⟨w.1.1, w.1.2.1, e⟩ ⟨u.1.1, u.1.2.1, rfl⟩
  exact ⟨s, h.2.2.2.2 s k W w (q ▸ u), q⟩
omit g in
theorem exists_norm_ev_le_on_sheet (m : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, f ∈ W) : ∃ M, ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, f ∈ W ∧ ‖X.ev W f‖ ≤ M := by
  by_cases f0 : f = 0
  · exact ⟨0, fun W w => by simp [f0, place_ev_zero w.1.1]⟩
  obtain ⟨q, -, -, qm, q1⟩ := exists_clearing_poles_off_sheet hp ht le h (Δ := ⊥) f0 (by simp) m
  obtain ⟨U, -, -, k⟩ := exists_norm_eval_max_on_circle hp ht h.1 fun W w => (qm W w).2
  exact ⟨_, fun W w => ⟨m W w, by simpa [place_ev_mul w.1.1 (qm W w.1).1 (m W w), q1 W w] using k W w.1⟩⟩
theorem div_sub_mem_on_sheet_of_ev_eq_zero (fj : ∀ s ∈ J, s f = f) (m : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, f ∈ W) {U} (u : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) (z : X.ev U f = 0) : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, f / (t - X.c (X.ev U t)) ∈ W := fun W w => by
  by_cases e : X.ev U t = X.ev W t
  · obtain ⟨s, k, rfl⟩ := exists_smul_eq_of_ev_eq ht h u w e
    rw [← ev_smul_apply_of_fixes_c u.1.1 (mem_Fx_insert_Cs_iff.1 (le k)).2 (m U u), fj s k] at z
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, e]
    exact div_le_one_of_le₀ (valuation_le_valuation_sub_ev hp ht le g w.1 (fun s k e => h.2.2.2.2 s k _ w (e.symm ▸ w)) fj ((ev_eq_zero_iff_valuation_lt_one w.1.1 (m _ w)).1 z)) zero_le
  · exact (div_mem_and_ev_div w.1.1 (m W w) (sub_mem w.1.2.1 (c_mem_valuationSubring w.1.1 _)) (by rw [place_ev_sub w.1.1 w.1.2.1 (c_mem_valuationSubring w.1.1 _), placeValue_const w.1.1]; exact sub_ne_zero.2 (Ne.symm e))).1
theorem norm_ev_le_mul_of_ev_centre_eq_zero (fj : ∀ s ∈ J, s f = f) {M : ℝ} (m : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, f ∈ W ∧ ‖X.ev W f‖ ≤ M) (z : X.ev V f = 0) : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W f‖ ≤ M * ‖(X.ev W t - X.ev V t) / ρ‖ := fun W w => by
  have d := div_sub_mem_on_sheet_of_ev_eq_zero hp ht le g h fj (fun W w => (m W w).1) h.2.1 z
  have r := norm_pos_iff.2 h.1
  have e W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : ‖X.ev W f‖ = ‖X.ev W (f / (t - X.c (X.ev V t)))‖ * ‖X.ev W t - X.ev V t‖ := by
    rw [← norm_mul, ← placeValue_const w.1.1 (X.ev V t), ← place_ev_sub w.1.1 w.1.2.1 (c_mem_valuationSubring w.1.1 _), placeValue_const w.1.1, ← place_ev_mul w.1.1 (d W w) (sub_mem w.1.2.1 (c_mem_valuationSubring w.1.1 _)), div_mul_cancel₀ _ (sub_const_ne_zero_of_transcendental₂ ht _)]
  rw [e W w, norm_div, mul_div_left_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left (s0_max hp ht h h.1 le_rfl (fun U u => ⟨d U u, fun q => by rw [le_div_iff₀ r, ← q, ← e U u]; exact (m U u).2⟩) W w) (norm_nonneg _)
omit g in
theorem exists_lt_one_norm_ev_sub_one_le_on_sheet (fj : ∀ s ∈ J, s f = f) (m : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W.valuation f = 1) (o : X.ev V f = 1) : ∃ δ < (1 : ℝ), ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W f - 1‖ ≤ δ := by
  have u W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).1 (m W w)
  obtain ⟨M, hM⟩ := exists_norm_ev_le_on_sheet hp ht le h fun W w => (u W w).1
  obtain ⟨N, hN⟩ := exists_norm_ev_le_on_sheet hp ht le h fun W w => (inv_mem_and_ev_inv w.1.1 (u W w).1 (u W w).2).1
  have N0 := (norm_nonneg _).trans (hN V h.2.1).2
  obtain ⟨Q, hQ⟩ := exists_polynomial_approx_on_sheet hp ht h le fj hM (ε := (N + 2)⁻¹) (by positivity)
  have e1 : (N + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨δ, d, l⟩ := exists_norm_one_sub_prod_eval_div_le Q.roots fun a k => not_le.1 fun n => by
    obtain ⟨W, w, rfl⟩ := exists_mem_sheet_ev_sub_div_eq h n
    have a := hQ W w
    have c := (hN W w).2
    rw [(Polynomial.isRoot_of_mem_roots k).eq_zero, sub_zero] at a
    rw [(inv_mem_and_ev_inv w.1.1 (u W w).1 (u W w).2).2, norm_inv] at c
    linarith [le_inv_of_le_inv₀ (norm_pos_iff.2 (u W w).2) a]
  have a := hQ V h.2.1
  rw [o, sub_self, zero_div, norm_sub_rev] at a
  have n := s0_one (a.trans_lt e1)
  have n0 := norm_ne_zero_iff.1 (n.trans_ne one_ne_zero)
  refine ⟨max δ (N + 2)⁻¹, max_lt d e1, fun W w => ?_⟩
  have c := l _ (norm_ev_sub_div_le_one h w.1)
  rw [← mul_div_mul_left _ _ (Polynomial.leadingCoeff_ne_zero.2 fun z : Q = 0 => n0 (by simp [z])), ← Polynomial.eval_C_mul, ← Polynomial.eval_C_mul, ← (IsAlgClosed.splits Q).eq_prod_roots, one_sub_div n0, norm_div, n, div_one, norm_sub_rev] at c
  simpa only [sub_add_sub_cancel] using norm_add_le_of_norm_le₂ (norm_add_le_of_norm_le₂ (le_max_of_le_right (hQ W w)) (le_max_of_le_left c)) (le_max_of_le_right a)
omit hp ht le g h
theorem sheetWeierstrassFactorization_holds : SheetWeierstrassFactorization := by
  classical
  intro p _ X hp H v ht le g h fj
  refine ⟨fun y0 => ?_, fun ρ b l k => (s0_sub hp ht k (Sh_and_Sp_subset_of_norm_le h k.1 l).1).trans (Sh_and_Sp_subset_of_norm_le h k.1 l).2, fun H' l g' un => exists_sheet_of_unramified hp ht (l.trans le) g' Set.finite_empty h.2.1.1.1 h.2.1.1.2.1 (by simp)
    fun s k e => un s (h.2.2.2.2 s k _ h.2.1 (e.symm ▸ h.2.1)) e⟩
  have fi := ((ev_holds₂ p X hp).2 v.t ht).2.2 v.y y0
  have ex z : ∃ k : ℤ, (k ≠ 0 → ∃ W ∈ v.P, X.ev W v.t = z ∧ W.valuation v.y ≠ 1) ∧ ∀ W ∈ v.P, X.ev W v.t = z → W.valuation (v.y / (v.t - X.c z) ^ k) = 1 := by
    by_cases q : ∃ W ∈ v.P, X.ev W v.t = z ∧ W.valuation v.y ≠ 1
    · obtain ⟨U, u, rfl, -⟩ := id q
      obtain ⟨k, hk⟩ := exists_valuation_eq_valuation_sub_zpow hp ht le g u.1 (fun s k e => h.2.2.2.2 s k _ u (e.symm ▸ u)) fj y0
      refine ⟨k, fun _ => q, fun W w e => ?_⟩
      obtain ⟨s, j, rfl⟩ := exists_smul_eq_of_ev_eq ht h u w e.symm
      have := (valuation_smul_eq_one_iff (s := s) (W := U) (f := v.y / (v.t - X.c (X.ev U v.t)) ^ k)).2 (by rw [map_div₀, map_zpow₀, ← hk, div_self (by simpa)])
      rwa [map_div₀, map_zpow₀, map_sub, fj s j, (mem_Fx_insert_Cs_iff.1 (le j)).1, (mem_Fx_insert_Cs_iff.1 (le j)).2] at this
    · exact ⟨0, fun n => absurd rfl n, fun W w e => by simpa using by_contra fun n => q ⟨W, w, e, n⟩⟩
  choose k k1 k2 using ex
  let n := Finsupp.ofSupportFinite k (Set.Finite.subset fi fun z m q => (k1 z m).elim fun W w => w.2.2 (q W ⟨w.1.1.1, w.1.1.2.1, w.2.1⟩))
  set R := n.prod fun a k => (v.t - X.c a) ^ k with hR
  have u W (w : W ∈ v.P) : W.valuation (v.y / R) = 1 := by
    rw [← k2 _ W w rfl, map_div₀, map_div₀, hR, map_finsuppProd, Finsupp.prod_eq_single (X.ev W v.t) (fun a _ ne => by
      rw [map_zpow₀, (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).2 ⟨sub_mem w.1.2.1 (c_mem_valuationSubring w.1.1 _), by rw [place_ev_sub w.1.1 w.1.2.1 (c_mem_valuationSubring w.1.1 _), placeValue_const w.1.1]; exact sub_ne_zero.2 ne.symm⟩, one_zpow]) (by simp)]
    rfl
  have c := (valuation_eq_one_iff_mem_and_ev_ne_zero h.2.1.1.1).1 (u _ h.2.1)
  have R0 : R ≠ 0 := fun z => by simpa [z] using u _ h.2.1
  set y := X.c (X.ev v.V (v.y / R))⁻¹ * (v.y / R) with hy
  have yj s (j : s ∈ H) : s y = y := by
    simp only [hy, hR, map_mul, map_div₀, map_finsuppProd, map_zpow₀, map_sub, fj s j, (mem_Fx_insert_Cs_iff.1 (le j)).1, (mem_Fx_insert_Cs_iff.1 (le j)).2]
  have y1 W (w : W ∈ v.P) : W.valuation y = 1 := by rw [hy, map_mul, u W w, valuation_c_eq_one w.1.1 (inv_ne_zero c.2), one_mul]
  have o : X.ev v.V y = 1 := by rw [hy, place_ev_c_mul h.2.1.1.1 _ c.1, inv_mul_cancel₀ c.2]
  obtain ⟨δ, d, l⟩ := exists_lt_one_norm_ev_sub_one_le_on_sheet hp ht le h yj y1 o
  have ym W (w : W ∈ v.P) := ((valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).1 (y1 W w)).1
  have e W (w : W ∈ v.P) : X.ev W (y - 1) = X.ev W y - 1 := by rw [place_ev_sub w.1.1 (ym W w) (one_mem _), placeValue_one w.1.1]
  refine ⟨X.ev v.V (v.y / R), n, y, ?_, fun a m => ?_, fun W w => ⟨ym W w, (l W w).trans_lt d, ?_⟩⟩
  · rw [hy, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ c.2, map_one, one_mul, mul_div_cancel₀ _ R0]
  · obtain ⟨W, w, rfl, -⟩ := k1 a (Finsupp.mem_support_iff.1 m)
    exact mem_closedBall_iff_norm.1 w.1.2.2
  · have := norm_ev_le_mul_of_ev_centre_eq_zero hp ht le g h (f := y - 1) (M := 1) (fun s j => by rw [map_sub, yj s j, map_one]) (fun W w => ⟨sub_mem (ym W w) (one_mem _), e W w ▸ (l W w).trans d.le⟩) (by rw [e _ h.2.1, o, sub_self]) W w
    rwa [e W w, one_mul] at this
end ProPGrothendieck.CurvesOverTowers

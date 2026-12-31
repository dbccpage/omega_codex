import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.ZerosAndPolesCount
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {O : OpenSubgroup Q}
theorem div_mem_of_valuation_le₄ {V : X.ValuationRings} {x y : X.Ω} (h : V.valuation x ≤ V.valuation y) : x / y ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ h zero_le
theorem mem_fixing_coordinate_of_mem_preimage {g : X.Au} (h : g ∈ A.LayerAutomorphismSet O.toSubgroup) : g ∈ X.PointwiseFixingSubgroup (insert A.t X.ConstantField₃) := re_le A.mp.rc A.mp.ft h.1
theorem mem_iff_and_eval_eq_of_smul_eq {g : X.Au} (h : g ∈ A.LayerAutomorphismSet O.toSubgroup) {V W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (e : g • V = W) {f : X.Ω} (m : f ∈ A.LayerFunctionSet O.toSubgroup) : (f ∈ W ↔ f ∈ V) ∧ (f ∈ V → X.ev W f = X.ev V f) := by
  subst e
  have := m g h
  exact ⟨by rw [← apply_mem_smul_valuationSubring_iff (s := g) (V := V), this], fun k => by rw [← ev_smul_apply_of_fixes_c v (mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_of_mem_preimage h)).2 k, this]⟩
theorem coordinate_mem_fibreSums : A.t ∈ A.LayerFunctionSet O.toSubgroup := fun _ h => (mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_of_mem_preimage h)).1
theorem valuation_le_valuation_local_parameter (hp : p ≠ 2) (V : A.P) {f : X.Ω} (m : f ∈ A.LayerFunctionSet O.toSubgroup) (l : V.1.valuation f < 1) : V.1.valuation f ≤ V.1.valuation (A.t - X.c (X.ev V A.t)) :=
  valuation_le_parameter_of_unramified (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0) (lp_cg padicSimpson_w0) hp (co_rc0 A.mp O) (fun _ h => A.mp.ft h.1) V.2 m l
theorem cj_of_np_of_ev_eq {V W W' : A.P} {ρ b} (h : A.LayerPlaceCondition O.toSubgroup V ρ b) (a : A.IsNearbyPlace V ρ b W) (a' : A.IsNearbyPlace V ρ b W') (e : X.ev W A.t = X.ev W' A.t) : A.AreConjugatePlaces₂ O.toSubgroup W W' := by
  obtain ⟨s, m, k⟩ := exists_smul_eq_of_mem_PP_singleton A.mp.rc.1 (V := W) (W := W') ⟨W.2.1, W.2.2.1, e⟩ ⟨W'.2.1, W'.2.2.1, rfl⟩
  exact ⟨s, h.2.2.2.2 s m _ a (k ▸ a'), k⟩
theorem near_point_mono_radius {V W : A.P} {ρ r : Qb p} {b} (l : ‖r‖ ≤ ‖ρ‖) (a : A.IsNearbyPlace V r b W) : A.IsNearbyPlace V ρ b W := ⟨PP_mono (Metric.closedBall_subset_closedBall l) a.1, a.2⟩
theorem conjugate_centres_of_sheets_meet (hp : p ≠ 2) {V V' W W' : A.P} {ρ : Qb p} {b b'} (h : A.LayerPlaceCondition O.toSubgroup V ρ b) (h' : A.LayerPlaceCondition O.toSubgroup V' ρ b')
    (mx : ∀ f ∈ A.LayerFunctionSet O.toSubgroup, ∀ M : ℝ, (∀ W, A.IsNearbyPlace V ρ b W → f ∈ W.1 ∧ (‖X.ev W A.t - X.ev V A.t‖ = ‖ρ‖ → ‖X.ev W f‖ ≤ M)) → ∀ W, A.IsNearbyPlace V ρ b W → ‖X.ev W f‖ ≤ M)
    (e : X.ev V A.t = X.ev V' A.t) (a : A.IsNearbyPlace V ρ b W) (a' : A.IsNearbyPlace V' ρ b' W') (l : ‖X.ev W A.t - X.ev V A.t‖ < ‖ρ‖) (c : A.AreConjugatePlaces₂ O.toSubgroup W W') : A.AreConjugatePlaces₂ O.toSubgroup V V' := by
  have r0 := norm_pos_iff.2 h.1
  have bb : ∀ Z, A.IsNearbyPlace V ρ b Z → b' ∈ Z.1 ∧ ‖X.ev Z b'‖ ≤ 1 := fun Z z => by
    obtain ⟨x, y⟩ := (h'.2.2.2.1 _ (e ▸ z.1.2.2)).2.2 Z ⟨Z.2.1, Z.2.2.1, rfl⟩
    refine ⟨x, y.elim le_of_lt fun y => ?_⟩
    simpa using (IsUltrametricDist.norm_add_le_max (X.ev Z b' - 1) 1).trans (max_le y.le norm_one.le)
  have cm := fun (Z : A.P) => c_mem_valuationSubring Z.2.1
  have nm : b' - X.c (X.ev V b') ∈ A.LayerFunctionSet O.toSubgroup := fun s hs => by rw [map_sub, h'.2.2.1 s hs, (mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_of_mem_preimage hs)).2]
  have rg : ∀ Z, A.IsNearbyPlace V ρ b Z → (b' - X.c (X.ev V b')) / (A.t - X.c (X.ev V A.t)) ∈ Z.1 := fun Z z => by
    by_cases k : X.ev Z A.t = X.ev V A.t
    · obtain ⟨s, m, q⟩ := cj_of_np_of_ev_eq h h.2.1 z k.symm
      refine div_mem_of_valuation_le₄ (k ▸ valuation_le_valuation_local_parameter hp Z nm ?_)
      rw [← (mem_iff_and_eval_eq_of_smul_eq m V.2.1 q h'.2.2.1).2 (bb V h.2.1).1]
      exact valuation_sub_placeValue_lt_one Z.2.1 (bb Z z).1
    · exact (div_mem_and_ev_div Z.2.1 (sub_mem (bb Z z).1 (cm Z _)) (sub_mem Z.2.2.1 (cm Z _)) (by rwa [place_ev_sub Z.2.1 Z.2.2.1 (cm Z _), placeValue_const Z.2.1, sub_ne_zero])).1
  have vl : ∀ Z, A.IsNearbyPlace V ρ b Z → ‖X.ev Z b' - X.ev V b'‖ = ‖X.ev Z ((b' - X.c (X.ev V b')) / (A.t - X.c (X.ev V A.t)))‖ * ‖X.ev Z A.t - X.ev V A.t‖ := fun Z z => by
    have := place_ev_mul Z.2.1 (rg Z z) (sub_mem Z.2.2.1 (cm Z (X.ev V A.t)))
    rw [div_mul_cancel₀ _ (sub_const_ne_zero_of_transcendental₂ A.mp.rc.1 _), place_ev_sub Z.2.1 Z.2.2.1 (cm Z _), place_ev_sub Z.2.1 (bb Z z).1 (cm Z _), placeValue_const Z.2.1, placeValue_const Z.2.1] at this
    rw [this, norm_mul]
  have := mx _ (fun s hs => by rw [map_div₀, nm s hs, map_sub, coordinate_mem_fibreSums s hs, (mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_of_mem_preimage hs)).2]) ‖ρ‖⁻¹ (fun Z z => ⟨rg Z z, fun k => by
    rw [← one_div, le_div_iff₀ r0, ← k, ← vl Z z]
    exact ultrametric_norm_sub_le_of_le_of_le (bb Z z).2 (bb V h.2.1).2⟩) W a
  have q : ‖X.ev W b' - X.ev V b'‖ < 1 := by
    rw [vl W a]
    refine (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans_lt ?_
    rwa [inv_mul_lt_one₀ r0]
  obtain ⟨s, m, k⟩ := c
  have q' := a'.2
  rw [(mem_iff_and_eval_eq_of_smul_eq m W.2.1 k h'.2.2.1).2 (bb W a).1] at q'
  refine cj_of_np_of_ev_eq h' ⟨⟨V.2.1, V.2.2.1, by simp [e]⟩, ?_⟩ h'.2.1 e
  simpa using (IsUltrametricDist.norm_add_le_max (X.ev V b' - X.ev W b') (X.ev W b' - 1)).trans_lt (max_lt (by rwa [norm_sub_rev]) q')
theorem exists_zero_add_of_norm_le_on_circle {V : A.P} {r : Qb p} {b G K : X.Ω} (h : A.IsNearbyPlace V r b V)
    (mx : ∀ f ∈ A.LayerFunctionSet O.toSubgroup, ∀ M : ℝ, (∀ W, A.IsNearbyPlace V r b W → f ∈ W.1 ∧ (‖X.ev W A.t - X.ev V A.t‖ = ‖r‖ → ‖X.ev W f‖ ≤ M)) → ∀ W, A.IsNearbyPlace V r b W → ‖X.ev W f‖ ≤ M)
    (g : G ∈ A.LayerFunctionSet O.toSubgroup) (k : K ∈ A.LayerFunctionSet O.toSubgroup) (g' : ∀ W : A.P, G ∈ W.1) (k' : ∀ W : A.P, K ∈ W.1) (z : X.ev V G = 0)
    (c : ∀ W, A.IsNearbyPlace V r b W → ‖X.ev W A.t - X.ev V A.t‖ = ‖r‖ → 3 * ‖X.ev W K‖ ≤ ‖X.ev W G‖) : ∃ W, A.IsNearbyPlace V r b W ∧ X.ev W (G + K) = 0 := by
  by_contra n
  push Not at n
  have d := fun W w => div_mem_and_ev_div W.2.1 (k' W) (add_mem (g' W) (k' W)) (n W w)
  have := mx (K / (G + K)) (fun s hs => by rw [map_div₀, map_add, g s hs, k s hs]) 2⁻¹ (fun W w => ⟨(d W w).1, fun e => by
    rw [(d W w).2, norm_div, div_le_iff₀ (norm_pos_iff.2 (n W w)), place_ev_add W.2.1 (g' W) (k' W)]
    have := norm_sub_le (X.ev W G + X.ev W K) (X.ev W K)
    rw [add_sub_cancel_right] at this
    linarith [c W w e]⟩) V h
  have e := place_ev_add V.2.1 (g' V) (k' V)
  rw [z, zero_add] at e
  rw [(d V h).2, ← e, div_self (n V h), norm_one] at this
  norm_num at this
theorem exists_norm_eval_le_mul_off_zeros (hp : p ≠ 2) {G H : X.Ω} {m : ℕ} {V : Fin m → A.P} (zs : A.IsZeroSetRepresentatives O.toSubgroup G V) (G0 : G ≠ 0) (h : ∀ W : A.P, H ∈ W.1) {U : A.P} {ρ b} (sq : A.LayerPlaceCondition O.toSubgroup U ρ b) {ε : ℝ} (e0 : 0 < ε) :
    ∃ C : ℝ, ∀ W, A.IsNearbyPlace U ρ b W → (∀ j, ε ≤ ‖X.ev W A.t - X.ev (V j) A.t‖) → ‖X.ev W H‖ ≤ C * ‖X.ev W G‖ := by
  classical
  have um : ∀ (W : A.P) j, A.t - X.c (X.ev (V j) A.t) ∈ W.1 := fun W j => sub_mem W.2.2.1 (c_mem_valuationSubring W.2.1 _)
  have rg : ∀ W : A.P, H * (∏ j, (A.t - X.c (X.ev (V j) A.t))) / G ∈ W.1 := fun W => by
    by_cases z : X.ev W G = 0
    · obtain ⟨j, s, a, k⟩ := (zs.2.2 W).1 z
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← mul_assoc, mul_div_assoc]
      refine mul_mem (mul_mem (h W) (prod_mem fun i _ => um W i)) (div_mem_of_valuation_le₄ ?_)
      rw [zs.1.2.2 W z, (mem_iff_and_eval_eq_of_smul_eq a (V j).2.1 k coordinate_mem_fibreSums).2 (V j).2.2.1]
    · exact (div_mem_and_ev_div W.2.1 (mul_mem (h W) (prod_mem fun i _ => um W i)) (zs.1.1.2.1 W) z).1
  obtain ⟨M, hM⟩ := taylorPoly_bd hp (co_rc0 A.mp O) (fun _ h => A.mp.ft h.1) sq fun W w => rg ⟨W, w⟩
  refine ⟨M / ε ^ m, fun W w l => ?_⟩
  have := place_ev_mul W.2.1 (rg W) (zs.1.1.2.1 W)
  rw [div_mul_cancel₀ _ G0, place_ev_mul W.2.1 (h W) (prod_mem fun i _ => um W i), place_ev_prod W.2.1 _ _ fun i _ => um W i] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hM W w) (norm_nonneg _))
  rw [← norm_mul, ← this, norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => e0.le) fun j _ => by rw [place_ev_sub W.2.1 W.2.2.1 (c_mem_valuationSubring W.2.1 _), placeValue_const W.2.1]; exact l j
end ProPGrothendieck.HyperbolicCurves

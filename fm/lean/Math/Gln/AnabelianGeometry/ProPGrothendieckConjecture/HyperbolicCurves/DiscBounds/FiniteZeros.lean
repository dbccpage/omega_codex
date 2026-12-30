import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.BoundOffZeros

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem exists_zeros_mul_of_separated {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {O : OpenSubgroup Q} {G u : X.Ω} {m : ℕ} {V W0 : Fin m → A.P}
    (zs : A.IsZeroSetRepresentatives O.toSubgroup G V) (G0 : G ≠ 0) (u0 : u ≠ 0) (uO : u ∈ A.LayerFunctionSet O.toSubgroup) (lw' : A.Lw O.toSubgroup (G * u)) (pm : ∀ Z w w', IsParameterWithDlog A.t A.B Z w w' → u ∈ Z)
    (up : ∀ Z : A.P, X.ev Z G ≠ 0 → u ∈ Z.1) {R : Fin m → A.P → Prop} (nV : ∀ i, R i (V i)) (n0 : ∀ i, R i (W0 i)) (z0 : ∀ i, X.ev (W0 i) (G * u) = 0)
    (sep : ∀ i j W W', R i W → R j W' → A.AreConjugatePlaces₂ O.toSubgroup W W' → i = j) : ∃ W : Fin m → A.P, A.IsZeroSetRepresentatives O.toSubgroup (G * u) W ∧ ∀ i, R i (W i) := by
  classical
  obtain ⟨L, fg, hL, cL, tL, -⟩ := is_fld hp A O
  have mL : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O.toSubgroup := fun s => by rw [hL]; rfl
  have mf : ∀ f, f ∈ L ↔ f ∈ A.LayerFunctionSet O.toSubgroup := Set.ext_iff.1 cL
  obtain ⟨⟨⟨g1, g2, g3⟩, g4, g5⟩, zi, zz⟩ := zs
  have wL : ∀ Z w w', IsParameterWithDlog A.t A.B Z w w' → w' ∈ L := by
    rintro Z w w' (⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩)
    exacts [sub_mem tL (L.algebraMap_mem _), neg_mem tL]
  have uL := (mf _).2 uO
  have k3 := lw'.1
  have k4 := lw'.2.1
  have reg : ∀ Z : A.P, (X.ev Z G = 0 → X.ev Z (G * u) = 0) → u ∈ Z.1 := fun Z h => by
    by_cases z : X.ev Z G = 0
    · have := div_mem_of_valuation_le₄ ((valuation_le_valuation_local_parameter hp Z k3 ((ev_eq_zero_iff_valuation_lt_one Z.2.1 (k4 Z)).1 (h z))).trans (g5 Z z).ge)
      rwa [mul_div_cancel_left₀ _ G0] at this
    · exact up Z z
  have zV : ∀ i, X.ev (V i) G = 0 := fun i => (zz _).2 ⟨i, 1, (mL 1).1 (one_mem _), one_smul _ _⟩
  obtain ⟨W, w1, w2, w3⟩ : ∃ W : Fin m → A.P, (∀ i, R i (W i)) ∧ (∀ i, X.ev (W i) (G * u) = 0) ∧ ∀ i, u ∈ (V i).1 → W i = V i := by
    refine ⟨fun i => if u ∈ (V i).1 then V i else W0 i, fun i => ?_, fun i => ?_, fun i h => if_pos h⟩ <;> beta_reduce <;> split_ifs with h
    exacts [nV i, n0 i, by rw [place_ev_mul (V i).2.1 (g2 _) h, zV, zero_mul], z0 i]
  have w4 : ∀ i, u ∉ (V i).1 → X.ev (W i) G ≠ 0 := fun i n z => by
    obtain ⟨j, c⟩ := (zz _).1 z
    obtain rfl := sep j i _ _ (nV j) (w1 i) c
    obtain ⟨s, k, e⟩ := c
    exact n ((mem_iff_and_eval_eq_of_smul_eq k (V j).2.1 e uO).1.1 (reg _ fun _ => w2 j))
  have K : ∀ Z ∈ X.PP u {0}, (∃ i : {i // u ∉ (V i).1}, ∃ g ∈ X.PointwiseFixingSubgroup L, g • (W i).1 = Z) ∧ PadicSimpsonCocycles.IsUniformiserIn X L Z u := fun Z z => by
    refine exists_smul_eq_and_unramified_of_zeros_poles hp fg uL (fun h => ?_) (I := {i // u ∉ (V i).1}) (P := fun i => (V i.1).1) (W := fun i => (W i.1).1) (fun Y v n => ?_) (fun i => ⟨(V i).2.1, ?_⟩) (fun i => ?_)
      (fun i j s k e => Subtype.ext (sep _ _ _ _ (w1 i) (w1 j) ⟨s, (mL s).1 k, e⟩)) z
    · obtain ⟨x, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 h
      exact u0 (by rw [← placeValue_const z.1 x, show X.ev Z _ = 0 from z.2.2, map_zero])
    · have y : Y ∈ X.PP A.t A.Bᶜ := by_contra fun y => by
        obtain ⟨w, w', h⟩ := exists_pm_iff_pl_and_notMem_PP.2 ⟨v, y⟩
        exact n (pm Y w w' h)
      obtain ⟨i, s, k, e⟩ := (zz ⟨Y, y⟩).1 (by_contra fun z => n (reg ⟨Y, y⟩ fun h => (z h).elim))
      exact ⟨⟨i, fun h => n ((mem_iff_and_eval_eq_of_smul_eq k (V i).2.1 e uO).1.2 h)⟩, s, (mL s).2 k, e⟩
    · have := (valuation_eq_one_iff_mem_and_ev_ne_zero (V i).2.1).2 ⟨k4 _, fun h => i.2 (reg _ fun _ => h)⟩
      rw [map_mul, g5 _ (zV i)] at this
      have e := (eq_inv_of_mul_eq_one_left this).trans (map_inv₀ _ _).symm
      exact ⟨inv_mem uL, e ▸ valuation_sub_placeValue_lt_one (V i).2.1 (V i).2.2.1, fun f k l => e ▸ valuation_le_valuation_local_parameter hp _ ((mf f).1 k) l⟩
    · have k := reg (W i) fun _ => w2 i
      exact ⟨(W i).2.1, k, (mul_eq_zero.1 ((place_ev_mul (W i).2.1 (g2 _) k).symm.trans (w2 i))).resolve_left (w4 i i.2)⟩
  have un : ∀ Z, IsPlaceTrivialOnConstants ℚ_[p] Z → u ∈ Z → (Z ∈ X.PP A.t A.Bᶜ → X.ev Z G = 0) → Z.valuation u = 1 := fun Z v k h => (valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨k, fun z => by
    obtain ⟨i, s, q, e⟩ := (K Z ⟨v, k, z⟩).1
    exact w4 i i.2 (((mem_iff_and_eval_eq_of_smul_eq ((mL s).1 q) (W i).2.1 e g1).2 (g2 _)).symm.trans (h (e ▸ smul_mem_PP_of_mem_Fx_insert_Cs (fx_le_fx_insert_Cs tL q) (W i).2)))⟩
  have zu : ∀ Z : A.P, X.ev Z (G * u) = 0 → X.ev Z G ≠ 0 → Z.1 ∈ X.PP u {0} := fun Z z n =>
    ⟨Z.2.1, reg Z fun _ => z, (mul_eq_zero.1 ((place_ev_mul Z.2.1 (g2 _) (reg Z fun _ => z)).symm.trans z)).resolve_left n⟩
  refine ⟨W, ⟨⟨lw', fun Z w w' h => ?_, fun Z z => ?_⟩, fun i j => sep i j _ _ (w1 i) (w1 j), fun Z => ⟨fun z => ?_, ?_⟩⟩, w1⟩
  · have v := pl_of_pm_homomorphismSpace h
    have k := pm Z w w' h
    have e := un Z v k fun y => ((exists_pm_iff_pl_and_notMem_PP.1 ⟨w, w', h⟩).2 y).elim
    have e' : Z.valuation (w' * (G * u)) = Z.valuation (w' * G) := by rw [← mul_assoc, map_mul, e, mul_one]
    refine (g4 Z w w' h).imp (fun n => ((valuation_eq_one_iff_mem_and_ev_ne_zero v).1 (e'.trans ((valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨(g3 Z w w' h).1, n⟩))).2) fun n => ⟨n.1, ?_, e' ▸ n.2.2⟩
    exact (mf _).1 (mul_mem (wL Z w w' h) ((mf _).2 k3))
  · by_cases n : X.ev Z G = 0
    · rw [map_mul, un Z Z.2.1 (reg Z fun _ => z) fun _ => n, mul_one, g5 Z n]
    · have k := (K Z (zu Z z n)).2
      rw [map_mul, (valuation_eq_one_iff_mem_and_ev_ne_zero Z.2.1).2 ⟨g2 Z, n⟩, one_mul]
      exact (valuation_le_valuation_local_parameter hp Z uO k.2.1).antisymm (k.2.2 _ (sub_mem tL (L.algebraMap_mem _)) (valuation_sub_placeValue_lt_one Z.2.1 Z.2.2.1))
  · by_cases n : X.ev Z G = 0
    · obtain ⟨i, s, k, e⟩ := (zz Z).1 n
      exact ⟨i, s, k, by rw [w3 i ((mem_iff_and_eval_eq_of_smul_eq k (V i).2.1 e uO).1.1 (reg Z fun _ => z)), e]⟩
    · obtain ⟨i, s, k, e⟩ := (K Z (zu Z z n)).1
      exact ⟨i, s, (mL s).1 k, e⟩
  · rintro ⟨i, s, k, e⟩
    rw [(mem_iff_and_eval_eq_of_smul_eq k (W i).2.1 e k3).2 (k4 _), w2]
theorem simpleZerosMoveContinuously_of (_hR : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.GeneratorsAndCharacterOnLine) (s0 : ProPGrothendieck.HyperbolicCurves.S0) : ProPGrothendieck.HyperbolicCurves.SimpleZerosMoveContinuously := by
  intro p _ X hp Q _ _ _ _ _ _ A O' _ G H m V ρ b zs lw sq
  classical
  obtain ⟨O, hO⟩ : ∃ O : OpenSubgroup Q, O.toSubgroup = O'.toSubgroup := ⟨O'.toOpenSubgroup, rfl⟩
  rw [← hO] at zs lw sq ⊢
  have mx := fun i => (s0 p X hp Q A O ⊥ (V i) ρ (b i) (sq i) (by simp)).2.2.2
  obtain ⟨L, fg, hL, cL, tL, -⟩ := is_fld hp A O
  have mL : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O.toSubgroup := fun s => by rw [hL]; rfl
  have mf : ∀ f, f ∈ L ↔ f ∈ A.LayerFunctionSet O.toSubgroup := Set.ext_iff.1 cL
  have ht := A.mp.rc.1
  obtain ⟨⟨⟨g1, g2, g3⟩, g4, g5⟩, zi, zz⟩ := id zs
  obtain ⟨h1, h2, h3⟩ := lw
  have wL : ∀ Z w w', IsParameterWithDlog A.t A.B Z w w' → w' ∈ L := by
    rintro Z w w' (⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩)
    exacts [sub_mem tL (L.algebraMap_mem _), neg_mem tL]
  have pm : ∀ Z w w', IsParameterWithDlog A.t A.B Z w w' → G ≠ 0 ∧ H / G ∈ Z := fun Z w w' h => by
    have v := pl_of_pm_homomorphismSpace h
    have : w' * G ≠ 0 ∧ w' * H / (w' * G) ∈ Z := by
      rcases g4 Z w w' h with k | ⟨n, k⟩
      · exact ⟨fun e => k (by rw [e, place_ev_zero v]), (div_mem_and_ev_div v (h3 Z w w' h).1 (g3 Z w w' h).1 k).1⟩
      · exact ⟨((lp_cg padicSimpson_w0 p X hp L A.t tL ht (gm_mem_fx_of_fg fg) Z v).2.2 _ (cL ▸ k)).1,
          div_mem_of_valuation_le₄ (k.2.2 _ ((mf _).1 (mul_mem (wL Z w w' h) ((mf H).2 h1))) ((h3 Z w w' h).2.resolve_left n))⟩
    rw [mul_div_mul_left _ _ (left_ne_zero_of_mul this.1)] at this
    exact ⟨right_ne_zero_of_mul this.1, this.2⟩
  obtain ⟨Z0, v0, G0, f0⟩ : ∃ Z : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] Z ∧ G ≠ 0 ∧ H / G ∈ Z := by
    obtain ⟨c, hc⟩ := A.mp.ne
    obtain ⟨Z, z⟩ := PP_singleton_nonempty ht c
    exact ⟨Z, z.1, pm Z _ _ (.inl ⟨PP_mono (by simpa) z, rfl, rfl⟩)⟩
  have sm : ∀ x : Qb p, ∀ᶠ r : Qb p in 𝓝 0, x ≠ 0 → ‖r‖ < ‖x‖ := fun x => eventually_imp_distrib_left.2 fun h =>
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using h)
  obtain ⟨r, ⟨r1, r2⟩, r0⟩ := ((((sm ρ).and (eventually_all.2 fun i => eventually_all.2 fun j => sm (X.ev (V i) A.t - X.ev (V j) A.t))).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  replace r0 : r ≠ 0 := r0
  replace r1 : ∀ i : Fin m, ‖r‖ < ‖ρ‖ := fun i => r1 (sq i).1
  have nV : ∀ i, A.IsNearbyPlace (V i) r (b i) (V i) := fun i => ⟨⟨(V i).2.1, (V i).2.2.1, by simp⟩, (sq i).2.1.2⟩
  have sep : ∀ i j W W', A.IsNearbyPlace (V i) r (b i) W → A.IsNearbyPlace (V j) r (b j) W' → A.AreConjugatePlaces₂ O.toSubgroup W W' → i = j := fun i j W W' a a' c => by
    have x := mem_closedBall_iff_norm.1 a.1.2.2
    have x' := mem_closedBall_iff_norm.1 a'.1.2.2
    obtain ⟨s, k, e⟩ := id c
    rw [(mem_iff_and_eval_eq_of_smul_eq k W.2.1 e coordinate_mem_fibreSums).2 W.2.2.1] at x'
    refine zi i j (conjugate_centres_of_sheets_meet hp (sq i) (sq j) (fun f k M => mx i f k ρ M (sq i).1 le_rfl) (by_contra fun n => (r2 i j (sub_ne_zero.2 n)).not_ge ?_)
      (near_point_mono_radius (r1 i).le a) (near_point_mono_radius (r1 i).le a') (x.trans_lt (r1 i)) c)
    simpa using ultrametric_norm_sub_le_of_le_of_le x' x
  choose C hC using fun i => exists_norm_eval_le_mul_off_zeros hp zs G0 h2 (sq i) (norm_pos_iff.2 r0)
  have sa : ∀ c : ℝ, ∀ᶠ a : Qb p in 𝓝 0, ‖a‖ * c < 1 := fun c => (continuous_norm.mul continuous_const).continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨δ, δ0, hδ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((sa ‖X.ev Z0 (H / G)‖).and (eventually_all.2 fun i => sa (3 * C i)))
  refine ⟨δ, δ0, fun a ha => ?_⟩
  obtain ⟨a1, a2⟩ := hδ (mem_closedBall_zero_iff.2 ha)
  rw [Algebra.smul_def, ← c_eq_algebraMap₂]
  have k1 : X.c a * H ∈ A.LayerFunctionSet O.toSubgroup := (mf _).1 (mul_mem (L.algebraMap_mem a) ((mf H).2 h1))
  have k2 : ∀ W : A.P, X.c a * H ∈ W.1 := fun W => mul_mem (c_mem_valuationSubring W.2.1 a) (h2 W)
  choose W0 n0 z0 using fun i => exists_zero_add_of_norm_le_on_circle (nV i) (fun f k M => mx i f k r M r0 (r1 i).le) g1 k1 g2 k2 ((zz _).2 ⟨i, 1, (mL 1).1 (one_mem _), one_smul _ _⟩) fun W w e => by
    have := hC i W (near_point_mono_radius (r1 i).le w) fun j => by
      by_contra n
      refine (r2 i j (sub_ne_zero.2 fun q => n (q ▸ e.ge))).not_ge ?_
      simpa using ultrametric_norm_sub_le_of_le_of_le (not_le.1 n).le e.le
    rw [place_ev_c_mul W.2.1 _ (h2 W), norm_mul]
    linarith [mul_le_mul_of_nonneg_left this (norm_nonneg a), mul_le_mul_of_nonneg_right (a2 i).le (norm_nonneg (X.ev W G))]
  have k3 : G + X.c a * H ∈ A.LayerFunctionSet O.toSubgroup := (mf _).1 (add_mem ((mf _).2 g1) ((mf _).2 k1))
  have k4 : ∀ W : A.P, G + X.c a * H ∈ W.1 := fun W => add_mem (g2 W) (k2 W)
  have lw' : A.Lw O.toSubgroup (G + X.c a * H) := ⟨k3, k4, fun Z w w' h => by
    rw [mul_add, mul_left_comm]
    have c := c_mem_valuationSubring (pl_of_pm_homomorphismSpace h) a
    refine ⟨add_mem (g3 Z w w' h).1 (mul_mem c (h3 Z w w' h).1), or_iff_not_imp_left.2 fun n => Z.valuation.map_add_lt ((g3 Z w w' h).2.resolve_left n) ?_⟩
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((Z.valuation_le_one_iff _).2 c)).trans_lt ((h3 Z w w' h).2.resolve_left n)⟩
  obtain ⟨u, hu, eu⟩ : ∃ u, u = 1 + X.c a * (H / G) ∧ G + X.c a * H = G * u := ⟨_, rfl, by field_simp⟩
  have up : ∀ Z, IsPlaceTrivialOnConstants ℚ_[p] Z → H / G ∈ Z → u ∈ Z := fun Z v h => hu ▸ add_mem (one_mem _) (mul_mem (c_mem_valuationSubring v a) h)
  have u0 : u ≠ 0 := fun e => by
    have := place_ev_add v0 (one_mem _) (mul_mem (c_mem_valuationSubring v0 a) f0)
    rw [← hu, e, place_ev_zero v0, placeValue_one v0, place_ev_c_mul v0 _ f0] at this
    rw [← norm_mul, show a * _ = -1 by linear_combination -this] at a1
    simp at a1
  have uL : u ∈ L := hu ▸ add_mem (one_mem _) (mul_mem (L.algebraMap_mem a) (div_mem ((mf _).2 h1) ((mf _).2 g1)))
  rw [eu] at z0 lw' ⊢
  obtain ⟨W, x, y⟩ := exists_zeros_mul_of_separated hp zs G0 u0 ((mf _).1 uL) lw' (fun Z w w' h => up _ (pl_of_pm_homomorphismSpace h) (pm Z w w' h).2) (fun Z z => up _ Z.2.1 (div_mem_and_ev_div Z.2.1 (h2 Z) (g2 Z) z).1)
    (R := fun i W => A.IsNearbyPlace (V i) r (b i) W) nV n0 z0 sep
  exact ⟨W, x, fun i => near_point_mono_radius (r1 i).le (y i)⟩
end ProPGrothendieck.HyperbolicCurves

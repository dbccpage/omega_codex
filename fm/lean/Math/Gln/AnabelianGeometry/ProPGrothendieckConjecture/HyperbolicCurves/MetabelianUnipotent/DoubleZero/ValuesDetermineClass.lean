import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.DoubleZero.OrderAtZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.LeastOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
theorem exists_coboundary_combination_of_double_zero (b9 : B9) {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {h : ℕ} {x : Ix h → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) (ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q)) {X : ClosedCurveField p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) (cs : ∀ V, ¬ A.IsCuspPlace V)
    (nh : A.NonhyperellipticSeparation) {G : X.Ω} (lw : A.Lw ⊤ G) (rg : ∀ W, A.IsRegularAtPlace ⊤ G W) {V₀ : A.P} (z₀ : X.ev V₀ G = 0) (v₀ : V₀.1.valuation G = V₀.1.valuation (A.t - X.c (X.ev V₀ A.t)) ^ 2)
    (zs : ∀ W : A.P, X.ev W G = 0 → A.AreConjugatePlaces₂ ⊤ V₀ W ∨ W.1.valuation G = W.1.valuation (A.t - X.c (X.ev W A.t))) {ψ c c' : Y.Q → ℂ_[p]} {z : ℂ_[p]} (z0 : z ≠ 0) (zc : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (zc' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c')
    (hG : ∀ V, A.bz ψ (ψ - 1) V = z * X.ev V G) (H : ∀ V : A.P, X.ev V G = 0 → A.bz ψ c V = 0 ∧ A.bz ψ c' V = 0) : ∃ α α' : ℂ_[p], ¬ (α = 0 ∧ α' = 0) ∧ CharacterCochainCondition ⊤ ψ (α • c + (α' • c' + 0)) := by
  have hp := Y.odd
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have mp := A.mp
  have ht := mp.rc.1
  have C := (co_holds p X hp _ _ _ Y.Q _ mp ⊤).2 ψ
  have hρ := fun c => affine_matrix_cocycle_comp_openSubgroup mp ⊤ (ψ := ψ) (c := c)
  obtain ⟨N, hN⟩ : ∃ N : OpenSubgroup Y.Q, ∀ u ∈ N, ‖ψ u - 1‖ ≤ ((p : ℝ) ^ 12)⁻¹ := by
    obtain ⟨U, hU, o, m⟩ := mem_nhds_iff.1 (((zc.1 1 (one_mem _)).continuousAt univ_mem).eventually (Metric.closedBall_mem_nhds (ψ 1) (ε := ((p : ℝ) ^ 12)⁻¹) (by positivity)))
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
    exact ⟨N.toOpenSubgroup, fun u h => by simpa [zc.2.2.1, dist_eq_norm] using hU (hN h)⟩
  have ft : co_sub mp ⊤ ≤ X.PointwiseFixingSubgroup {A.t} := fun s h => mp.ft h.1
  have rc := co_rc0 mp ⊤
  have jl := re_le rc ft
  have hh : ∀ V : A.P, ∃ h, (∀ s ∈ co_sub mp ⊤, s h = h) ∧ (∀ W ∈ X.PP A.t A.Bᶜ, h ∈ W) ∧ X.ev V h ≠ 0 ∧ ∀ W ∈ X.PP A.t {X.ev V A.t}, X.ev W h ≠ 0 → ∃ s ∈ co_sub mp ⊤, s • V.1 = W := fun V => by
    have P : X.PP A.t {X.ev V A.t} ⊆ X.PP A.t A.Bᶜ := PP_mono (Set.singleton_subset_iff.2 V.2.2.2)
    have : ∀ W, ∃ h, (∀ s ∈ co_sub mp ⊤, s h = h) ∧ (∀ W ∈ X.PP A.t A.Bᶜ, h ∈ W) ∧ X.ev V h ≠ 0 ∧ (W ∈ X.PP A.t {X.ev V A.t} → X.ev W h ≠ 0 → ∃ s ∈ co_sub mp ⊤, s • W = V.1) := fun W => by
      by_cases o : W ∈ X.PP A.t {X.ev V A.t} ∧ ¬ ∃ s ∈ co_sub mp ⊤, s • W = V.1
      · have := mt (nh ⟨W, P o.1⟩ V) o.2
        push Not at this
        obtain ⟨g, a, b, d⟩ := this
        exact ⟨g, a.1, fun U u => a.2.1 ⟨U, u⟩, d, fun _ e => (e b).elim⟩
      · exact ⟨1, by simp, by simp, by simp [placeValue_one V.2.1], fun a _ => not_not.1 (not_and.1 o a)⟩
    choose g g1 g2 g3 g4 using this
    obtain ⟨R, r1, r2, r3⟩ := exists_finite_place_representatives hp ht jl (homomorphismSpace_gm_of_rc rc) (Set.finite_singleton (X.ev V A.t))
    refine ⟨∏ W ∈ r2.toFinset, g W, fun s m => by rw [map_prod]; exact Finset.prod_congr rfl fun W _ => g1 W s m, fun U u => prod_mem fun W _ => g2 W U u,
      by rw [place_ev_prod V.2.1 _ _ fun W _ => g2 W V V.2]; exact Finset.prod_ne_zero_iff.2 fun W _ => g3 W, fun W w o => ?_⟩
    rw [place_ev_prod w.1 _ _ fun U _ => g2 U W (P w)] at o
    obtain ⟨U, u, s, m, rfl⟩ := r3 W w
    obtain ⟨s', m', e⟩ := g4 U (r1 u) ((mem_smul_and_ev_smul_eq_of_fixed (jl m) (r1 u).1 (g1 U s m) (g2 U U (P (r1 u)))).2 ▸ Finset.prod_ne_zero_iff.1 o U (r2.mem_toFinset.2 u))
    exact ⟨s * s'⁻¹, mul_mem m (inv_mem m'), by rw [← e, mul_smul, inv_smul_smul]⟩
  choose g g1 g2 g3 g4 using hh
  have gr : ∀ W ∈ X.PP A.t A.Bᶜ, G ∈ W := fun W w => lw.2.1 ⟨W, w⟩
  have loc := fun {c c'} (zc : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (zc' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c') (V : A.P) e => order_cocycleForm_at_zero hp (hρ c zc) (hρ c' zc') ft (J' := co_sub mp N.toSubgroup) (fun s h => ⟨h.1, trivial⟩) (co_rc0 mp N) (fun s h => hN _ h.2) lw.1 gr (g1 V) (g2 V)
    (fun V v => ((((corner_entry_of_fieldNaturality fieldNaturality_holds p X hp _ _ _ V v).2 _ _ _).1 (hρ c zc) (hρ c zc)).1).symm.trans (hG ⟨V, v⟩)) V.2 (g4 V) (e := e)
  have fin : ∀ (V U : A.P) (e : ℕ) (φ : X.ValuationRings → ℂ_[p]), X.ev V (g U) ≠ 0 → V.1.valuation G = V.1.valuation (A.t - X.c (X.ev V A.t)) ^ e →
      (∃ ε > 0, ∃ K : ℝ, ∀ W ∈ X.PP A.t (Metric.ball (X.ev V A.t) ε), ‖X.ev W (g U)‖ ^ e * ‖φ W‖ ≤ K * ‖X.ev W A.t - X.ev V A.t‖ ^ e) →
      ∃ ρ b, ∃ M : ℝ, A.LayerPlaceCondition ⊤ V ρ b ∧ ∀ W, A.IsNearbyPlace V ρ b W → ‖φ W‖ ≤ M * ‖X.ev W G‖ := fun V U e φ n v ⟨ε, ε0, K, hK⟩ => by
    obtain ⟨ρ, b, sh⟩ := ((padicSimpson_areEdgeRepresentatives p X hp).2.1 _ _ _ 0 1 rc ft).1 V V.2
    obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min (norm_pos_iff.2 sh.1) ε0)
    rw [lt_min_iff] at r1
    obtain ⟨r', a, a0, a1, sh', a2⟩ := lower_bound_near_zero_of_order hp rc ft ((padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ V ρ b sh V sh.2.1 r (norm_pos_iff.1 r0) r1.1.le) V.2 (g1 U) (g2 U) (e := 0)
      (((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).2 ⟨g2 U V V.2, n⟩).trans (pow_zero _).symm)
    obtain ⟨r'', d, d0, d1, sh'', d2⟩ := lower_bound_near_zero_of_order hp rc ft sh' V.2 lw.1 gr v
    refine ⟨r'', b, |K| / d / a ^ e, sh'', fun W w => ?_⟩
    have q1 := a2 W ⟨PP_mono (Metric.closedBall_subset_closedBall d1) w.1, w.2⟩
    rw [pow_zero, mul_one] at q1
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos a0 e), div_mul_eq_mul_div, mul_div_assoc]
    calc _ ≤ ‖X.ev W (g U)‖ ^ e * ‖φ W‖ := by gcongr
      _ ≤ _ := hK W (PP_mono (Metric.closedBall_subset_ball ((d1.trans a1).trans_lt r1.2)) w.1)
      _ ≤ _ := mul_le_mul (le_abs_self K) ((le_div_iff₀' d0).2 (d2 W w)) (by positivity) (abs_nonneg K)
  obtain ⟨α, α', n, -, bd⟩ := loc zc zc' V₀ 2 le_rfl v₀ fun _ => H V₀ z₀
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ 0 := by simpa using d1_lin (-1) zc zc
  have z2 := d1_lin α zc (d1_lin α' zc' z1)
  have e : ∀ W, A.bz ψ (α • c + (α' • c' + 0)) W = α * A.bz ψ c W + α' * A.bz ψ c' W := fun W => by
    have : A.bz ψ 0 = 0 := by simpa using (C _ z1).2.1 1 _ z1
    have q := (C _ zc).2.1 α _ (d1_lin α' zc' z1)
    rw [(C _ zc').2.1 α' _ z1] at q
    exact (congrFun q W).trans (congrArg (α * A.bz ψ c W + ·) ((congrArg (α' * A.bz ψ c' W + ·) (congrFun this W)).trans (add_zero _)))
  refine ⟨α, α', n, b9 p Y S ⊤ h x fr ch X A tg cs rfl G ψ _ z lw rg z0 z2 hG fun V => ?_⟩
  by_cases o : A.AreConjugatePlaces₂ ⊤ V₀ V
  · obtain ⟨s, m, k⟩ := o
    have mv := fun {f} => mem_smul_and_ev_smul_eq_of_fixed (f := f) (jl m) V₀.2.1
    rw [k] at mv
    have et := (mv (mem_Fx_insert_Cs_iff.1 (jl m)).1 V₀.2.2.1).2
    have u0 := pow_ne_zero 2 (sub_const_ne_zero_of_transcendental₂ ht (X.ev V₀ A.t))
    have q := (valuation_eq_one_iff_mem_and_ev_ne_zero V₀.2.1).1 (show V₀.1.valuation (G / (A.t - X.c (X.ev V₀ A.t)) ^ 2) = 1 by rw [map_div₀, v₀, ← map_pow, div_self ((map_ne_zero _).2 u0)])
    have q' := mv (by rw [map_div₀, lw.1 s m, map_pow, map_sub, (mem_Fx_insert_Cs_iff.1 (jl m)).1, (mem_Fx_insert_Cs_iff.1 (jl m)).2]) q.1
    replace q := (valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).2 ⟨q'.1, q'.2 ▸ q.2⟩
    rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 u0), map_pow, ← et] at q
    simp only [e]
    exact fin V V₀ 2 _ ((mv (g1 _ s m) (g2 _ _ V₀.2)).2 ▸ g3 V₀) q (et ▸ bd)
  obtain ⟨i, i2, v, k⟩ : ∃ i : ℕ, i < 2 ∧ V.1.valuation G = V.1.valuation (A.t - X.c (X.ev V A.t)) ^ i ∧ (i ≠ 0 → A.bz ψ (α • c + (α' • c' + 0)) V = 0) := by
    by_cases q : X.ev V G = 0
    · exact ⟨1, one_lt_two, ((zs V q).resolve_left o).trans (pow_one _).symm, fun _ => by rw [e]; simp [H V q]⟩
    · exact ⟨0, two_pos, ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).2 ⟨gr V V.2, q⟩).trans (pow_zero _).symm, fun n => (n rfl).elim⟩
  obtain ⟨_, _, -, q, bd⟩ := loc z2 z2 V i i2.le v fun n => ⟨k n, k n⟩
  obtain ⟨rfl, rfl⟩ := q i2.ne
  simp only [one_mul, zero_mul, add_zero] at bd ⊢
  exact fin V V i _ (g3 V) v bd
end ProPGrothendieck.HyperbolicCurves

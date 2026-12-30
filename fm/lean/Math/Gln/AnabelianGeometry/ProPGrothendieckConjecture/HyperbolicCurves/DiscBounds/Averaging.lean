import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.IntegralCombinations

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Topology
theorem exists_galois_fixed_norm_lt (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) {ε : ℝ} (e : 0 < ε) : ∃ ρ : Qb p, ρ ≠ 0 ∧ ‖ρ‖ < ε ∧ (∀ i, ‖ρ‖ < f i) ∧ ∀ σ : padicAbsGaloisGroup p, σ ρ = ρ := by
  obtain ⟨η, ⟨a, b⟩, c⟩ := ((((eventually_lt_nhds e).and (eventually_all.2 fun i => eventually_lt_nhds (h i))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := η) c
  refine ⟨algebraMap ℚ_[p] _ r, by simpa using r0, ?_, fun i => ?_, fun σ => σ.commutes r⟩ <;> rw [norm_algebraMap']
  exacts [r1.trans a, r1.trans (b i)]
theorem exists_index_sum_sign_dvd_two {m : ℕ} (i : Fin 4 → Fin m) (h : ¬ (i 0 = i 1 ∧ i 2 = i 3 ∨ i 0 = i 2 ∧ i 1 = i 3)) : ∃ (j : Fin m) (i' : Fin 3 → Fin m), j ∉ Set.range i' ∧ (∀ k, i k ≠ j → i k ∈ Set.range i') ∧
    (∑ k, if i k = j then (![1, -1, -1, 1] : Fin 4 → ℤ) k else 0) ∣ 2 := by
  simp only [Fin.sum_univ_four, Fin.forall_fin_succ, Set.mem_range, Fin.exists_fin_succ]
  have k : ∀ n : ℤ, n = 1 ∨ n = 2 ∨ n = -1 → n ∣ 2 := by rintro _ (rfl | rfl | rfl) <;> decide
  by_cases a : i 3 = i 0
  · by_cases b : i 0 = i 1
    · exact ⟨i 2, ![i 0, i 1, i 3], by simp; grind, by simp, k _ (by simp; grind)⟩
    by_cases c : i 0 = i 2
    · exact ⟨i 1, ![i 0, i 2, i 3], by simp; grind, by simp, k _ (by simp; grind)⟩
    · exact ⟨i 0, ![i 1, i 2, i 1], by simp; grind, by simp; grind, k _ (by simp; grind)⟩
  by_cases b : i 0 = i 1 ∨ i 0 = i 2
  · exact ⟨i 3, ![i 0, i 1, i 2], by simp; grind, by simp, k _ (by simp; grind)⟩
  · exact ⟨i 0, ![i 1, i 2, i 3], by simp; grind, by simp, k _ (by simp; grind)⟩
theorem mv_of (hR : RestrictionCompositionFormRules ∧ OrderOfZeroOfForms ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ GeneratorsAndCharacterOnLine) (s0 : S0) (k0 : K0) (zm : SimpleZerosMoveContinuously) : AdditionalZeroCondition := by
  obtain ⟨co, -, ga, we, zg⟩ := hR
  intro p _ X hp Q _ _ _ _ _ _ A O tg Γ G m V i i6 gs fG zs rt nd
  classical
  have uq := (ga p X hp Q A tg).2.1
  obtain ⟨_, x, -, z1, z2⟩ := (zg p X hp Q A O tg).1
  have Z := mv_z z1 z2
  obtain ⟨_, n, _, l, F, -, hL, -, hl, -⟩ := we p X hp Q A tg O
  obtain ⟨j, i', j1, j2, j3⟩ := exists_index_sum_sign_dvd_two i nd
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p], u * (∑ k, if i k = j then (![1, -1, -1, 1] : Fin 4 → ℤ) k else 0 : ℤ) = 1 := by
    refine (isUnit_of_dvd_unit (Int.cast_dvd_cast (α := ℤ_[p]) _ _ j3) ?_).exists_left_inv
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun e => hp ?_)
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 (by exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd 2).1 e)
  obtain ⟨H₀, l0, n0, z0⟩ := i6 j i' j1
  obtain ⟨H, lH, fH, nH, zH⟩ := mv_avg gs hp _ hL l0 (rt j) n0
  have rk : A.HasRank₂ O.toSubgroup 1 := by
    by_contra! c
    have : ∀ f ∈ Submodule.span (Qb p) (Set.range F), (V j).1.valuation f < 1 := fun f k => by
      induction k using Submodule.span_induction with
      | mem f k =>
        obtain ⟨a, rfl⟩ := k
        refine (ev_eq_zero_iff_valuation_lt_one (V j).2.1 (((hL _).2 (Submodule.subset_span ⟨a, rfl⟩)).2.1 _)).1 (by_contra fun e => c ⟨fun _ => l a, fun _ => (hl a).1.1, linearIndependent_unique_iff.2 fun o => e ?_⟩)
        have := ((hl a).2 (V j)).symm.trans (congrFun o _)
        rwa [coe_Qb_eq_algebraMap, Pi.zero_apply, map_eq_zero] at this
      | zero => simp
      | add _ _ _ _ a b => exact Valuation.map_add_lt _ a b
      | smul a f _ b => rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (((V j).1.valuation_le_one_iff _).2 (c_mem_valuationSubring (V j).2.1 a))).trans_lt b
    exact nH ((ev_eq_zero_iff_valuation_lt_one (V j).2.1 (lH.2.1 _)).2 (this H ((hL H).1 lH)))
  refine ⟨H, lH, fun ε e0 => ?_⟩
  choose ρ₀ b sh₀ using fun k => mv_sh (N := O.toOpenSubgroup) hp co (V k)
  obtain ⟨ρ, r0, r1, r2, r3⟩ := exists_galois_fixed_norm_lt p (fun k : Fin m × Fin m => min ‖ρ₀ k.1‖ (if X.ev (V k.2) A.t = X.ev (V k.1) A.t then 1 else ‖X.ev (V k.2) A.t - X.ev (V k.1) A.t‖))
    (fun k => lt_min (norm_pos_iff.2 (sh₀ k.1).1) (by split_ifs with c; exacts [one_pos, norm_pos_iff.2 (sub_ne_zero.2 c)])) e0
  have sh : ∀ k, A.LayerPlaceCondition O.toSubgroup (V k) ρ (b k) := fun k => (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ (sh₀ k) _ (sh₀ k).2.1 ρ r0 ((r2 (k, k)).le.trans (min_le_left _ _))
  have sep : ∀ k k' W, A.IsNearbyPlace (V k) ρ (b k) W → A.IsNearbyPlace (V k') ρ (b k') W → k = k' := fun k k' W c d => zs.2.1 k k' (mv_sep (N := O.toOpenSubgroup) hp s0 (sh k) (sh k') c d fun o => by_contra fun e => by
    have := (r2 (k, k')).trans_le (min_le_right _ _)
    rw [if_neg e] at this
    exact this.not_ge o)
  by_cases bq : A.DivisorClassKillsWeightOne O.toSubgroup Γ ![1, -1, -1, 1] (V ∘ i)
  swap
  · exact ⟨0, ρ, b, V, by simpa using e0.le, r1.le, by simpa using fG, by simpa using zs, fun k => ⟨sh k, (sh k).2.1, rt k⟩, bq⟩
  obtain ⟨δ, d0, hδ⟩ := zm p X hp Q A O tg G H m V ρ b zs lH sh
  have lG := zs.1.1
  have gz : ∀ k, X.ev (V k) G = 0 := fun k => (zs.2.2 _).2 ⟨k, 1, ⟨one_mem _, by rw [co_one A.mp]; exact one_mem _⟩, one_smul _ _⟩
  have h0 := half_pos (norm_pos_iff.2 nH)
  obtain ⟨η, t0, t1⟩ := mv_lip (N := O.toOpenSubgroup) hp co (sh j) lH h0
  obtain ⟨η', t2, t3⟩ := mv_lip (N := O.toOpenSubgroup) hp co (sh j) lG (mul_pos (lt_min e0 d0) h0)
  obtain ⟨r, q0, q1, q2, -⟩ := exists_galois_fixed_norm_lt p ![η, η'] (by simp [Fin.forall_fin_two, t0.lt, t2.lt]) (norm_pos_iff.2 r0)
  obtain ⟨U, u1, u2, u3⟩ := k0 p X hp Q A O tg Γ (V j) r (b j) gs rk (rt j) ((padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ (sh j) _ (sh j).2.1 r q0 q1.le)
  have u4 := mem_closedBall_iff_norm.1 u1.1.2.2
  have u5 : A.IsNearbyPlace (V j) ρ (b j) U := ⟨PP_mono (Metric.closedBall_subset_closedBall q1.le) u1.1, u1.2⟩
  have h1 : ‖X.ev (V j) H‖ / 2 ≤ ‖X.ev U H‖ := by
    have := t1 U u5 (u4.trans (q2 0).le)
    have := norm_sub_norm_le (X.ev (V j) H) (X.ev U H)
    rw [norm_sub_rev] at this
    linarith
  have h2 := h0.trans_le h1
  have h3 : ‖-(X.ev U G / X.ev U H)‖ ≤ min ε δ := by
    have := t3 U u5 (u4.trans (q2 1).le)
    rw [gz, sub_zero] at this
    rw [norm_neg, norm_div, div_le_iff₀ h2]
    exact this.trans (mul_le_mul_of_nonneg_left h1 (lt_min e0 d0).le)
  have h4 : ∀ s ∈ Γ, X.res s (-(X.ev U G / X.ev U H)) = -(X.ev U G / X.ev U H) := fun s hs => by
    rw [map_neg, map_div₀, ← mv_ev gs hs u2 lG.1 (lG.2.1 U), ← mv_ev gs hs u2 lH.1 (lH.2.1 U), fG s hs, fH s hs]
  have h5 : X.ev U G + -(X.ev U G / X.ev U H) * X.ev U H = 0 := by rw [neg_mul, div_mul_cancel₀ _ (norm_pos_iff.1 h2), add_neg_cancel]
  generalize -(X.ev U G / X.ev U H) = a at h3 h4 h5
  obtain ⟨W, zw, nw⟩ := hδ a (h3.trans (min_le_right _ _))
  have ev : ∀ Y : A.P, X.ev Y (G + a • H) = X.ev Y G + a * X.ev Y H := fun Y => by
    rw [Algebra.smul_def, ← c_eq_algebraMap₂, place_ev_add Y.2.1 (lG.2.1 Y) (mul_mem (c_mem_valuationSubring Y.2.1 _) (lH.2.1 Y)), place_ev_c_mul Y.2.1 _ (lH.2.1 Y)]
  have fx : ∀ s ∈ Γ, s (G + a • H) = G + a • H := fun s hs => by rw [Algebra.smul_def, ← c_eq_algebraMap₂, map_add, map_mul, ← c_res_eq_apply_c, h4 s hs, fG s hs, fH s hs]
  have K : ∀ k (Y : A.P), A.IsNearbyPlace (V k) ρ (b k) Y → X.ev Y (G + a • H) = 0 → A.AreConjugatePlaces₂ O.toSubgroup (W k) Y := fun k Y c d => by
    obtain ⟨k', g, o, e⟩ := (zw.2.2 Y).1 d
    obtain rfl := sep k k' Y c (show Y.1 ∈ _ from e ▸ smul_mem_sheet_of_near (sh k') o (nw k'))
    exact ⟨g, o, e⟩
  refine ⟨a, ρ, b, W, h3.trans (min_le_left _ _), r1.le, fx, zw, fun k => ⟨sh k, nw k, fun s hs => ?_⟩, fun bw => u3 ?_⟩
  · obtain ⟨g, o, e⟩ := K k ⟨_, smul_mem_places_over_compl gs hs (W k).2⟩ (mv_stab (N := O.toOpenSubgroup) hp s0 gs (sh k) (rt k) (fun s _ => r3 _) (nw k) hs) (by
      have := ev_smul_apply_eq_res_ev (W k).2.1 s (zw.1.1.2.1 (W k))
      rwa [fx s hs, (zw.2.2 _).2 ⟨k, 1, ⟨one_mem _, by rw [co_one A.mp]; exact one_mem _⟩, one_smul _ _⟩, map_zero] at this)
    exact ⟨g, o, e.symm⟩
  refine mv_bd Z gs uq (V := V ∘ i) (fun k => i k = j) (fun k e => congrArg V e) (fun k => rt _) hu bq (integralCombination_congr_of_conjugate Z gs uq bw fun k => ?_)
  by_cases c : i k = j
  · simp only [Function.comp_apply, c, if_true]
    exact K j U u5 (by rw [ev, h5])
  · simp only [Function.comp_apply, c, if_false]
    obtain ⟨k', e⟩ := j2 k c
    exact K _ _ (sh _).2.1 (by rw [ev, gz, zH _ (rt _) (e ▸ z0 k'), mul_zero, add_zero])
end ProPGrothendieck.HyperbolicCurves

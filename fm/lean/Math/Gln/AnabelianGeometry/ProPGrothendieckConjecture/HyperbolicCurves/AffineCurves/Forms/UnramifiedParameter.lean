import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.QuotientInChart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {X : ClosedCurveField p} {t : X.Ω} (ht : Transcendental (Qb p) t) {W : X.ValuationRings}
include ht
theorem eventually_places_mem_Y0 (k : AnnulusChart X) (h : ∃ a b : Qb p, t = X.c a + X.c b * k.τ 0 ∨ t = X.c a + X.c b / k.τ 0) (m : W ∈ k.Y0) (tW : t ∈ W) :
    ∀ᶠ y in 𝓝 (X.ev W t), ∀ U ∈ X.PP t {y}, U ∈ k.Y0 := by
  obtain ⟨a, b, h⟩ := h
  have b0 := coeff_ne_zero_of_transcendental ht h
  obtain ⟨R, σ, -, e, e1, e2, -⟩ := exists_rootTower_sign_km_logDeriv k h
  have bc : X.c b ≠ 0 := (map_ne_zero _).2 b0
  have val : ∀ U, IsPlaceTrivialOnConstants ℚ_[p] U → t ∈ U → R 0 ∈ U ∧ X.ev U (R 0) = (X.ev U t - a) / b := fun U u tu => by
    have := div_mem_and_ev_div u (sub_mem tu (c_mem_valuationSubring u a)) (c_mem_valuationSubring u b) (by rwa [placeValue_const u])
    rwa [place_ev_sub u tu (c_mem_valuationSubring u a), placeValue_const u, placeValue_const u, show (t - X.c a) / X.c b = R 0 by rw [e]; field_simp; ring] at this
  have v1 := zpow_mem_and_ev_zpow m.1 m.2.1 m.2.2.2 σ
  rw [← e2] at v1
  have w0 : X.ev W (R 0) ≠ 0 := v1.2 ▸ zpow_ne_zero σ m.2.2.2
  have v2 : X.ev W (R 0) ^ σ ∈ k.Z \ {0} := by rw [← (zpow_mem_and_ev_zpow m.1 v1.1 w0 σ).2, ← e1]; exact m.2.2
  have q := (eventually_ne_nhds w0).and ((continuousAt_zpow₀ _ σ (.inl w0)).eventually (eventually_mem_chartDomain_diff_zero k v2))
  rw [(val W m.1 tW).2] at q
  have ct : ContinuousAt (fun y : Qb p => (y - a) / b) (X.ev W t) := by fun_prop
  refine (ct.eventually q).mono fun y hy U u => ?_
  obtain ⟨r1, r2⟩ := val U u.1 u.2.1
  rw [show X.ev U t = y from u.2.2] at r2
  have := zpow_mem_and_ev_zpow u.1 r1 (r2 ▸ hy.1) σ
  rw [← e1, r2] at this
  exact ⟨u.1, this.1, this.2 ▸ hy.2⟩
include hp
theorem norm_eval_le_of_cofinite_bound (v : IsPlaceTrivialOnConstants ℚ_[p] W) (tW : t ∈ W) {P R : X.ValuationRings → Prop} (h1 : ∀ᶠ y in 𝓝 (X.ev W t), ∀ U ∈ X.PP t {y}, P U) (h2 : ∀ᶠ y in cofinite, ∀ U ∈ X.PP t {y}, R U)
    (f : X.Ω) (η : NNReal) (h : ∀ U, P U → R U → ‖X.ev U f‖ ≤ η) : ‖X.ev W f‖ ≤ η := by
  obtain ⟨δ, δ0, hδ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  obtain ⟨r, r0, hr⟩ := NormedField.exists_norm_lt (Qb p) δ0
  obtain ⟨-, c1, c2⟩ := circle_charts_with_derivation_of_base padicSimpson_w0 p X hp t ht
  obtain ⟨k, g, e⟩ := c1 (X.ev W t - r) r (norm_pos_iff.1 r0)
  have y := (c2 k _ _ g e).2.2.1
  refine (((chart_maximumPrinciple_holds p X hp k).1 f η).2.1 ((eventually_cofinite_chart_places ht (.inl e) h2).mono fun z hz m U u => ?_) W (y ▸ ⟨v, tW, by simp⟩)).2
  have u' : U ∈ k.Y := ⟨u.1, u.2.1, (show X.ev U (k.τ 0) = z from u.2.2) ▸ m⟩
  have u'' := y ▸ u'
  refine h U (hδ ?_ U ⟨u.1, u''.2.1, rfl⟩) (hz ⟨U, u'⟩ u.2.2).2
  rw [mem_closedBall_iff_norm, show X.ev U t - X.ev W t = X.ev U t - (X.ev W t - r) + -r by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((le_of_eq u''.2.2).trans hr.le) (by rw [norm_neg]; exact hr.le))
omit ht in
theorem exists_const_eq_ev_mul_of_charts {B : Set (Qb p)} {n : ℕ} {k : Fin n → AnnulusChart X} (co : SenTheoryCharts.ChartsCoverLine t B k) (M : ∀ i, CompletedChartRing (k i)) (g : ∀ i, (M i).A) {G : X.Ω} (G0 : G ≠ 0) (φ : X.ValuationRings → ℂ_[p])
    (h : ∀ i (W : (k i).Y), W.1 ∈ (k i).Y0 → φ W = X.ev W G * (M i).e W (g i)) : ∃ μ, ∀ V ∈ X.PP t Bᶜ, φ V = X.ev V G * μ := by
  have ⟨fB, fm, ht, cov, _⟩ := co
  have sub : ∀ i, (k i).Y0 ⊆ X.PP t Bᶜ := fun i => cov ▸ Set.subset_iUnion (fun i => (k i).Y0) i
  have u : ∀ a b : ℂ_[p], ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  have ap : ∀ η : NNReal, 0 < η → ∀ i, ∃ f ∈ (k i).Rb, ∀ W : (k i).Y, ‖(M i).e W (g i) - X.ev W f‖ ≤ η := fun η η0 i => by
    obtain ⟨f, hf, b⟩ := exists_mem_Rb_norm_sub_j_le (M i) (g i) (δ := η) η0
    exact ⟨f, hf, fun W => by rw [← (M i).ej f hf, ← map_sub]; exact (norm_e_le_norm _ _ _).trans b⟩
  have z : ∀ a : ℂ_[p], (∀ η : NNReal, 0 < η → ‖a‖ ≤ η) → a = 0 := fun a h => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by rw [zero_add]; exact h ⟨ε, e.le⟩ e)
  have cs : ∀ i j V (a : V ∈ (k i).Y0) (b : V ∈ (k j).Y0), (M i).e ⟨V, Y0_subset_Y a⟩ (g i) = (M j).e ⟨V, Y0_subset_Y b⟩ (g j) := fun i j V a b => sub_eq_zero.1 (z _ fun η η0 => by
    obtain ⟨f, hf, q⟩ := ap η η0 i
    obtain ⟨f', hf', q'⟩ := ap η η0 j
    have e : ∀ U (a : U ∈ (k i).Y0) (b : U ∈ (k j).Y0), ‖X.ev U (f - f')‖ = ‖(X.ev U f : ℂ_[p]) - X.ev U f'‖ := fun U a b => by
      rw [place_ev_sub a.1 (mem_valuationSubring_of_mem_Rb hf ⟨U, Y0_subset_Y a⟩) (mem_valuationSubring_of_mem_Rb hf' ⟨U, Y0_subset_Y b⟩), ← coe_Qb_sub, coe_Qb_eq_algebraMap, norm_algebraMap_padicComplex]
    have := norm_eval_le_of_cofinite_bound hp ht a.1 (sub i a).2.1 (P := fun U => U ∈ (k i).Y0 ∧ U ∈ (k j).Y0) (((eventually_places_mem_Y0 ht _ (fm i) a (sub i a).2.1).and (eventually_places_mem_Y0 ht _ (fm j) b (sub i a).2.1)).mono
      fun y h U u => ⟨h.1 U u, h.2 U u⟩) (((ev_holds₂ p X hp).2 t ht).2.2 G G0) (f - f') η fun U ⟨a, b⟩ v => by
        have r := (h i ⟨U, Y0_subset_Y a⟩ a).symm.trans (h j ⟨U, Y0_subset_Y b⟩ b)
        have r := mul_left_cancel₀ (by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 ((valuation_eq_one_iff_mem_and_ev_ne_zero a.1).1 v).2) r
        rw [e U a b, ← sub_sub_sub_cancel_left _ _ ((M i).e ⟨U, Y0_subset_Y a⟩ (g i))]
        exact (u _ _).trans (max_le (r ▸ q' ⟨U, Y0_subset_Y b⟩) (q ⟨U, Y0_subset_Y a⟩))
    rw [e V a b] at this
    rw [show ∀ x y : ℂ_[p], x - y = x - X.ev V f - (y - X.ev V f' - (X.ev V f - X.ev V f')) from fun x y => by ring]
    exact (u _ _).trans (max_le (q ⟨V, _⟩) ((u _ _).trans (max_le (q' ⟨V, _⟩) this))))
  have ex : ∀ V, ∃ a, ∀ i (m : V ∈ (k i).Y0), a = (M i).e ⟨V, Y0_subset_Y m⟩ (g i) := fun V => by
    by_cases e : ∃ i, V ∈ (k i).Y0
    · obtain ⟨j, b⟩ := e
      exact ⟨_, fun i m => cs j i V b m⟩
    · exact ⟨0, fun i m => (e ⟨i, m⟩).elim⟩
  choose γ hγ using ex
  by_cases ne : (X.PP t Bᶜ).Nonempty
  · obtain ⟨W, w⟩ := ne
    refine ⟨γ W, fun V v => ?_⟩
    obtain ⟨i, m⟩ := Set.mem_iUnion.1 (cov ▸ v)
    rw [h i ⟨V, Y0_subset_Y m⟩ m, ← hγ V i m, sub_eq_zero.1 (z _ fun η η0 => senTheory_s1 p X hp t B n k γ η co (fun i => ?_) V v W w)]
    obtain ⟨f, hf, q⟩ := ap η η0 i
    exact ⟨f, hf.2, fun U a => hγ U i a ▸ q ⟨U, Y0_subset_Y a⟩⟩
  · exact ⟨0, fun V v => (ne ⟨V, v⟩).elim⟩
theorem un_of_unramified_extension {J J' : Subgroup X.Au} (hJ : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (le : J' ≤ J) (g : AutomorphismCondition X (· ∈ J')) (v : IsPlaceTrivialOnConstants ℚ_[p] W) (st : ∀ s ∈ J, s • W = W → s ∈ J') {u : X.Ω}
    (h : PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W u) : PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J', s x = x} W u := by
  obtain ⟨-, L, -, e, e', -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 t J ht hJ (gm_mono_germ g fun _ h => le h)
  rw [← e'] at h
  have tL : t ∈ L := by rw [← SetLike.mem_coe, e']; exact fun s h => (mem_Fx_insert_Cs_iff.1 (hJ h)).1
  obtain ⟨u0, -, H⟩ := (lp_cg padicSimpson_w0 p X hp L t tL ht (e ▸ gm_mono_germ g fun _ h => le h) W v).2.2 u h
  refine (inertia_km_and_un_at_place (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0) (lp_cg padicSimpson_w0) hp ht (le.trans hJ) g v u0 h.2.1 fun s hs => mem_Fx_iff_forall_apply_eq.1 (e ▸ le hs) u h.1).2 fun s hs m => st s ?_ m
  exact e ▸ (((H u h.1 1 (pow_one _).symm).2 one_ne_zero).2 u (pow_one _) s hs m).2 (mem_Fx_insert_Cs_iff.1 hs).1
end
theorem unramifiedParameter_statement_of_base_facts (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) : BB := by
  intro p _ X hp Q _ _ _ _ _ _ A O G ψ c z tg ⟨lw, rg, zs⟩ z0 zc hG hz
  have on := (hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p X hp Q A tg).1
  obtain ⟨t, B, J, π, mp⟩ := A
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht := mp.rc.1
  have hρ := affine_matrix_cocycle_comp_openSubgroup mp O zc
  obtain ⟨N, hN⟩ : ∃ N : OpenSubgroup Q, ∀ u ∈ N, u ∈ O ∧ ‖ψ u - 1‖ ≤ ((p : ℝ) ^ 12)⁻¹ := by
    have := ((zc.1 1 (one_mem _)).continuousAt O.mem_nhds_one).eventually (Metric.closedBall_mem_nhds (ψ 1) (ε := ((p : ℝ) ^ 12)⁻¹) (by positivity))
    obtain ⟨U, hU, o, m⟩ := mem_nhds_iff.1 (inter_mem O.mem_nhds_one this)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
    exact ⟨N.toOpenSubgroup, fun u h => ⟨(hU (hN h)).1, by simpa [zc.2.2.1, dist_eq_norm] using (hU (hN h)).2⟩⟩
  have le : co_sub mp N.toSubgroup ≤ co_sub mp O.toSubgroup := fun s h => ⟨h.1, (hN _ h.2).1⟩
  have ft : co_sub mp O.toSubgroup ≤ X.PointwiseFixingSubgroup {t} := fun s h => mp.ft h.1
  have hρ' := rc_of_le_subgroup hρ (co_rc0 mp N) le
  have hθ : ∀ V ∈ X.PP t Bᶜ, th X t (fun s => !![(ψ ∘ π) s]) V 0 0 = z * X.ev V G := fun V v =>
    ((((corner_entry_of_fieldNaturality fieldNaturality_holds p X hp t B _ V v).2 _ _ _).1 hρ hρ).1).symm.trans (hG ⟨V, v⟩)
  have G0 : G ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ := mp.rc.2.1.exists_notMem
    obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 y).1
    exact sub_const_ne_zero_of_transcendental₂ ht _ (by simpa using (zs ⟨V, v.1, v.2.1, (show X.ev V t = y from v.2.2) ▸ hy⟩ (place_ev_zero v.1)).symm)
  obtain ⟨n, k, co, ne⟩ := cn_holds₂ p X hp t B ht mp.rc.2.1 mp.ne
  choose a ne using ne
  have M := fun i => (mo_holds₂ p X hp (k i)).some
  choose g hg using fun i => exists_chart_quotient_eq_ev_mul hp (M i) hρ' (le.trans ft) (ne i) (co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (k i).Y0) i) (fun s h => (hN _ h.2).2) G0
    ⟨fun s h => lw.1 s (le h), fun V v => lw.2.1 ⟨V, v⟩, fun V w w' h => (lw.2.2 V w w' h).1⟩ hθ (fun W w w' h => (rg W w w' h).imp_right fun ⟨n, u⟩ => by
      have v : IsPlaceTrivialOnConstants ℚ_[p] W := h.elim (·.1.1) (·.1)
      have e : ∀ s ∈ J, s • W = W → π s = 1 := fun s a b => by_contra fun o => n ⟨v, s, a, b, o⟩
      refine ⟨un_of_unramified_extension hp ht (re_le hρ ft) le (gm_mem_of_rc hρ') v (fun s a b => ⟨a.1, by rw [e s a.1 b]; exact one_mem _⟩) u, fun s a b => ?_⟩
      simpa [e s a.1 b, co_one mp] using congrFun (congrFun hρ.2.2.2.1 0) 1) fun V v e => ⟨hz ⟨V, v⟩ e, zs ⟨V, v⟩ e⟩
  obtain ⟨μ, hμ⟩ := exists_const_eq_ev_mul_of_charts hp co M g G0 _ hg
  obtain ⟨y, hy, u⟩ := (mp.rc.2.1.eventually_cofinite_notMem.and (((ev_holds₂ p X hp).2 t ht).2.2 G G0)).exists
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 y).1
  have u := (valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (u V v)
  have v : V ∈ X.PP t Bᶜ := ⟨v.1, v.2.1, (show X.ev V t = y from v.2.2) ▸ hy⟩
  refine ⟨μ / z, fun q hq => ?_⟩
  obtain ⟨s, hs, rfl⟩ := on q
  have m : s ∈ co_sub mp O.toSubgroup := ⟨hs, hq⟩
  have v' := smul_mem_PP_of_mem_Fx_insert_Cs (re_le hρ ft m) v
  have r := congrFun (congrFun (th_smul_mul_eq_mul_th fieldNaturality_holds hp v hρ m (mem_Fx_singleton_iff.1 (ft m))) 0) 1
  rw [th_affine_eq fieldNaturality_holds hp v hρ, th_affine_eq fieldNaturality_holds hp v' hρ, hθ V v, hθ _ v', hμ V v, hμ _ v', (mem_smul_and_ev_smul_eq_of_fixed (re_le hρ ft m) v.1 (lw.1 s m) u.1).2] at r
  have u' : (X.ev V G : ℂ_[p]) ≠ 0 := by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 u.2
  generalize (X.ev V G : ℂ_[p]) = e at r u'
  simp [Matrix.mul_apply] at r
  refine mul_left_cancel₀ (mul_ne_zero z0 u') ?_
  field_simp
  refine mul_left_cancel₀ u' ?_
  linear_combination r
end ProPGrothendieck.HyperbolicCurves

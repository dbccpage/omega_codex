import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.FreeProPBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.FirstOrderClass

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace Asymptotics ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion Topology
open scoped Matrix Pointwise
theorem coboundary_of_norm_form_le {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) (G ψ c) (z : ℂ_[p]) (lw : A.Lw ⊤ G) (rg : ∀ W, A.IsRegularAtPlace ⊤ G W) (z0 : z ≠ 0) (zc : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (hG : ∀ V, A.bz ψ (ψ - 1) V = z * X.ev V G)
    (hz : ∀ V : A.P, ∃ ρ b, ∃ M : ℝ, A.LayerPlaceCondition ⊤ V ρ b ∧ ∀ W, A.IsNearbyPlace V ρ b W → ‖A.bz ψ c W‖ ≤ M * ‖X.ev W G‖) : CharacterCochainCondition ⊤ ψ c := by
  have hp := Y.odd
  have on := (galoisActionAndLayers_holds p X hp Y.Q A tg).1
  let O : OpenSubgroup Y.Q := ⊤
  obtain ⟨t, B, J, π, mp⟩ := A
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht := mp.rc.1
  have hρ := affine_matrix_cocycle_comp_openSubgroup mp O zc
  obtain ⟨N, hN⟩ : ∃ N : OpenSubgroup Y.Q, ∀ u ∈ N, u ∈ O ∧ ‖ψ u - 1‖ ≤ ((p : ℝ) ^ 12)⁻¹ := by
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
    obtain ⟨y, hy⟩ := mp.ne
    obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 y).1
    obtain e | ⟨-, e⟩ := rg V _ _ (.inl ⟨⟨v.1, v.2.1, (show X.ev V t = y from v.2.2) ▸ hy⟩, rfl, rfl⟩)
    · exact e (by rw [mul_zero, place_ev_zero v.1])
    · exact sub_const_ne_zero_of_transcendental₂ ht _ (by simpa using e.2.2 _ (fun s h => by
                                     have := mem_Fx_insert_Cs_iff.1 (re_le hρ ft h)
                                     rw [map_sub, this.1, this.2]) (valuation_sub_placeValue_lt_one v.1 v.2.1))
  obtain ⟨n, k, co, ne⟩ := cn_holds₂ p X hp t B ht mp.rc.2.1 mp.ne
  choose a ne using ne
  have M := fun i => (mo_holds₂ p X hp (k i)).some
  choose g hg using fun i => quotient_mem_chartRing hp (M i) hρ' (le.trans ft) (ne i) (co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (k i).Y0) i) (fun s h => (hN _ h.2).2) G0
    ⟨fun s h => lw.1 s (le h), fun V v => lw.2.1 ⟨V, v⟩, fun V w w' h => (lw.2.2 V w w' h).1⟩ hθ (fun W w w' h => (rg W w w' h).imp_right fun ⟨n, u⟩ => by
      have v : IsPlaceTrivialOnConstants ℚ_[p] W := h.elim (·.1.1) (·.1)
      have e : ∀ s ∈ J, s • W = W → π s = 1 := fun s a b => by_contra fun o => n ⟨v, s, a, b, o⟩
      refine ⟨un_of_unramified_extension hp ht (re_le hρ ft) le (gm_mem_of_rc hρ') v (fun s a b => ⟨a.1, by rw [e s a.1 b]; exact one_mem _⟩) u, fun s a b => ?_⟩
      simpa [e s a.1 b, co_one mp] using congrFun (congrFun hρ.2.2.2.1 0) 1) (co_rc0 mp O) ft fun V v =>
    let ⟨ρ, b, K, s, q⟩ := hz ⟨V, v⟩
    ⟨ρ, b, K, s, fun U u => q ⟨U, u⟩⟩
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
theorem eq_zero_of_norm_corner_le {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {G : X.Ω} {l c d : Y.Q → ℂ_[p]} (G0 : G ≠ 0) (lw : A.Lw ⊤ G) (rg : ∀ W, A.IsRegularAtPlace ⊤ G W) (D : IsFirstOrderDeformation₂ 1 l c d)
    (hG : ∀ W, A.bz 1 l W = X.ev W G) (b0 : A.bz 1 c = 0)
    (hz : ∀ V : A.P, X.ev V G = 0 → ∀ η > (0 : ℝ), ∃ ρ b, A.LayerPlaceCondition ⊤ V ρ b ∧ ∀ U, A.IsNearbyPlace V ρ b U → ‖A.co 1 l c d U‖ * ‖localParameterAt V U‖ ≤ η * ‖X.ev U G‖) : c = 0 := by
  have hp := Y.odd
  have ht := A.mp.rc.1
  have hρ := representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_three D) ⊤
  simp only [Cu.co, Pi.one_apply, one_mul, localParameterAt, PadicComplex.norm_extends] at hρ hz
  have ft : co_sub A.mp (⊤ : OpenSubgroup Y.Q).toSubgroup ≤ X.PointwiseFixingSubgroup {A.t} := fun s h => A.mp.ft h.1
  have hθ := fun V v => th_upper_unipotent_three fieldNaturality_holds hp (V := V) v hρ
  obtain ⟨φ, hφ⟩ : ∃ φ : X.ValuationRings → ℂ_[p], ∀ V, th X A.t (fun s => !![1, l (A.π s), d (A.π s); 0, 1, c (A.π s); 0, 0, 1]) V 0 2 = φ V := ⟨_, fun _ => rfl⟩
  replace hθ := fun V v => (hθ V v).trans (show _ = !![0, (X.ev V G : ℂ_[p]), φ V; 0, 0, 0; 0, 0, 0] by
    rw [hφ, show cr X A.t 1 (fun s => c (A.π s)) V = 0 from congrFun b0 ⟨V, v⟩, show cr X A.t 1 (fun s => l (A.π s)) V = _ from hG ⟨V, v⟩])
  simp only [hφ] at hz
  obtain ⟨n, k, co, ne⟩ := cn_holds₂ p X hp A.t A.B ht A.mp.rc.2.1 A.mp.ne
  choose a ne using ne
  have M := fun i => (mo_holds₂ p X hp (k i)).some
  choose g hg using fun i => exists_chartRing_quotient_of_norm_le hp (M i) hρ ft (ne i) (co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (k i).Y0) i) G0
    ⟨lw.1, fun V v => lw.2.1 ⟨V, v⟩, fun V w w' h => (lw.2.2 V w w' h).1⟩ hθ (fun W w w' h => (rg W w w' h).imp_right fun ⟨n, u⟩ => ⟨u, fun s a b => by
      rw [show A.π s = 1 from by_contra fun o => n ⟨h.elim (·.1.1) (·.1), s, a.1, b, o⟩, firstOrderCocycle_apply_one D]⟩) fun V v z η y =>
    let ⟨ρ, b, s, q⟩ := hz ⟨V, v⟩ z η y
    ⟨ρ, b, s, fun U u => q ⟨U, u⟩⟩
  obtain ⟨μ, hμ⟩ := exists_const_eq_ev_mul_of_charts hp co M g G0 _ hg
  obtain ⟨y, hy, u⟩ := (A.mp.rc.2.1.eventually_cofinite_notMem.and (((ev_holds₂ p X hp).2 A.t ht).2.2 G G0)).exists
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 A.t ht).2.1 y).1
  have u := (valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (u V v)
  have v : V ∈ X.PP A.t A.Bᶜ := ⟨v.1, v.2.1, (show X.ev V A.t = y from v.2.2) ▸ hy⟩
  funext q
  obtain ⟨s, hs, rfl⟩ := (galoisActionAndLayers_holds p X hp Y.Q A tg).1 q
  have m : s ∈ co_sub A.mp (⊤ : OpenSubgroup Y.Q).toSubgroup := ⟨hs, trivial⟩
  have v' := smul_mem_PP_of_mem_Fx_insert_Cs (re_le hρ ft m) v
  have r := congrFun (congrFun (th_smul_mul_eq_mul_th fieldNaturality_holds hp v hρ m (mem_Fx_singleton_iff.1 (ft m))) 0) 2
  rw [hθ V v, hθ _ v', hμ V v, hμ _ v', (mem_smul_and_ev_smul_eq_of_fixed (re_le hρ ft m) v.1 (lw.1 s m) u.1).2] at r
  have u' : (X.ev V G : ℂ_[p]) ≠ 0 := by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 u.2
  generalize (X.ev V G : ℂ_[p]) = e at r u'
  simpa [Matrix.mul_apply, Fin.sum_univ_three, u'] using r
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} {V V' : A.P} {l c d : Y.Q → ℂ_[p]} {f G : X.Ω}
variable (A) in
theorem exists_place_conjugacy_representatives : ∃ 𝒱 : Set A.P, (∀ W, ∃ V ∈ 𝒱, A.AreConjugatePlaces₂ ⊤ V W) ∧ ∀ V ∈ 𝒱, ∀ W ∈ 𝒱, A.AreConjugatePlaces₂ ⊤ V W → V = W := by
  let s : Setoid A.P := ⟨A.AreConjugatePlaces₂ ⊤, fun _ => ⟨1, ⟨one_mem _, trivial⟩, one_smul _ _⟩, fun ⟨s, a, b⟩ => ⟨s⁻¹, ⟨inv_mem a.1, trivial⟩, inv_smul_eq_iff.2 b.symm⟩,
    fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨t * s, ⟨mul_mem c.1 a.1, trivial⟩, by rw [mul_smul, b, d]⟩⟩
  exact ⟨.range (Quotient.out (s := s)), fun W => ⟨_, ⟨⟦W⟧, rfl⟩, Quotient.mk_out W⟩, by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ c; exact congrArg _ ((Quotient.out_equiv_out (x := a) (y := b)).1 c)⟩
theorem exists_eventually_norm_eval_le (o : f ∈ A.LayerFunctionSet ⊤) (m : f ∈ V.1) : ∃ K : ℝ, ∀ᶠ W : A.P in nearbyPlacesFilter V, f ∈ W.1 ∧ ‖X.ev W f‖ ≤ K := by
  have ht := A.mp.rc.1
  obtain ⟨ρ, b, s⟩ := open_exists_sheet_of_openSubgroup V ⊤
  obtain ⟨δ, d0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (((eventually_cofinite.1 (eventually_cofinite_mem_of_mem_PP ht f)).subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
    (show X.ev V A.t ∉ _ \ {X.ev V A.t} from fun a => a.2 rfl))
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d0 (norm_pos_iff.2 s.1))
  rw [lt_min_iff] at r1
  have h := (padicSimpson_areEdgeRepresentatives p X Y.odd).2.2 _ _ _ _ _ _ s _ s.2.1 r (norm_pos_iff.1 r0) r1.2.le
  have y : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V r b, f ∈ W := fun W w => by
    by_cases e : X.ev W A.t = X.ev V A.t
    · obtain ⟨q, hq, rfl⟩ := (((ev_holds₂ p X Y.odd).2 _ ht).2.1 _).2 V ⟨V.2.1, V.2.2.1, rfl⟩ W ⟨w.1.1, w.1.2.1, e⟩
      exact (mem_smul_and_ev_smul_eq_of_fixed hq V.2.1 (o q (h.2.2.2.2 q hq V h.2.1 w)) m).1
    · exact by_contra fun n => hδ (Metric.closedBall_subset_closedBall r1.1.le w.1.2.2) ⟨fun a => n (a W ⟨w.1.1, w.1.2.1, rfl⟩), e⟩
  obtain ⟨β, hβ⟩ : ∃ β, ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → b ∈ W → β ∈ W ∧ (‖X.ev W b‖ = 1 → ‖X.ev W β‖ = 1) ∧ (‖X.ev W b‖ < 1 → β * f ∈ W) := by
    by_cases hb : IsAlgebraic (Qb p) b
    · obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 hb
      have := s0_one h.2.1.2
      rw [placeValue_const h.2.1.1.1] at this
      exact ⟨1, fun W v _ => ⟨one_mem _, fun _ => by rw [placeValue_one v, norm_one], fun l => absurd this (placeValue_const v a ▸ l).ne⟩⟩
    · exact s0_den hb f
  obtain ⟨U, -, -, hU⟩ := exists_norm_eval_max_on_circle Y.odd ht h.1 fun W m => (s0_val h W m).2.elim (hβ W m.1 (s0_val h W m).1).2.2 fun l => mul_mem (hβ W m.1 (s0_val h W m).1).1 (y W ⟨m, l⟩)
  refine ⟨_, ⊤, r, b, h, fun W w => ⟨y W w, le_trans ?_ (hU W w.1)⟩⟩
  have := hβ W W.2.1 (s0_val h W w.1).1
  rw [place_ev_mul W.2.1 this.1 (y W w), norm_mul, this.2.1 (s0_one w.2), one_mul]
theorem parameter_sub_value_mem_fibreSums : A.t - X.c (X.ev V A.t) ∈ A.LayerFunctionSet ⊤ := fun s a => by rw [map_sub, mem_Fx_singleton_iff.1 (A.mp.ft a.1), mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 a.1)]
variable (lw : A.Lw ⊤ G) (G0 : G ≠ 0) (hG : ∀ W, A.bz 1 l W = X.ev W G)
include lw G0
include hG in
theorem parameter_pow_div_notMem_of_isCoeffOfOrder_zero {n : ℕ} (a : isCoeffOfOrder V 1 l n 0) : (A.t - X.c (X.ev V A.t)) ^ n / G ∉ V.1 := fun m => by
  obtain ⟨K, k⟩ := exists_eventually_norm_eval_le (fun s o => by rw [map_div₀, map_pow, parameter_sub_value_mem_fibreSums s o, lw.1 s o]) m
  refine isLittleO_irrefl frequently_nearby_localParameterAt_pow_ne_zero ((IsBigO.of_bound K (k.mono fun W w => ?_)).trans_isLittleO a)
  have u := sub_mem W.2.2.1 (c_mem_valuationSubring W.2.1 (X.ev V A.t))
  have := place_ev_mul W.2.1 w.1 (lw.2.1 W)
  rw [div_mul_cancel₀ _ G0, place_ev_pow W.2.1 u, place_ev_sub W.2.1 W.2.2.1 (c_mem_valuationSubring W.2.1 _), placeValue_const W.2.1] at this
  rw [zero_mul, sub_zero, hG, norm_pow, localParameterAt, PadicComplex.norm_extends, PadicComplex.norm_extends, ← norm_pow, this]
  exact norm_mul_le_mul_of_le_of_le w.2 le_rfl
omit G0
include hG
theorem exists_norm_corner_mul_localParameterAt_le (D : IsFirstOrderDeformation₂ 1 l c d) (b0 : A.bz 1 c = 0) (cj : A.AreConjugatePlaces₂ ⊤ V V') (h : (fun W => A.co 1 l c d W * localParameterAt V W) =o[nearbyPlacesFilter V] A.bz 1 l) {η : ℝ} (η0 : 0 < η) :
    ∃ ρ b, A.LayerPlaceCondition ⊤ V' ρ b ∧ ∀ U, A.IsNearbyPlace V' ρ b U → ‖A.co 1 l c d U‖ * ‖localParameterAt V' U‖ ≤ η * ‖X.ev U G‖ := by
  obtain ⟨K, k⟩ := isCompact_univ.exists_bound_of_continuousOn D.1.2.1
  obtain ⟨N, ρ₁, b₁, h₁, h⟩ := isLittleO_iff.1 h η0
  obtain ⟨ρ, b, s⟩ := open_exists_sheet_of_openSubgroup V ⊤
  obtain ⟨r, r1, a, o⟩ := open_exists_small_sheet_inf s h₁ (lt_min (norm_pos_iff.2 s.1) (show 0 < η / (|K| + 1) by positivity))
  rw [le_min_iff, le_div_iff₀ (by positivity)] at r1
  have u := (padicSimpson_areEdgeRepresentatives p X Y.odd).2.2 _ _ _ _ _ _ s _ s.2.1 r a.1 r1.1
  have v : ∀ W, A.IsNearbyPlace V r b W → ‖A.co 1 l c d W‖ * ‖localParameterAt V W‖ ≤ η * ‖X.ev W G‖ := fun W m => by
    obtain ⟨U, u, e'⟩ := (a.2.2.2.1 _ m.1.2.2).2.1
    obtain ⟨q, hq, e⟩ := (((ev_holds₂ p X Y.odd).2 _ A.mp.rc.1).2.1 _).2 U ⟨u.1.1, u.1.2.1, e'⟩ W ⟨m.1.1, m.1.2.1, rfl⟩
    lift U to A.P using open_mem_unmarked_places_of_mem_sheet a u
    have mq := s.2.2.2.2 q hq U (o U u).1 (e ▸ ⟨PP_mono (Metric.closedBall_subset_closedBall r1.1) m.1, m.2⟩)
    have hρ := representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_three D) ⊤
    have w := h U (o U u).2
    simp only [Cu.co, Pi.one_apply, one_mul, Set.mem_ofPred_eq] at hρ w ⊢
    have f := congrFun (congrFun (th_smul_mul_eq_mul_th fieldNaturality_holds Y.odd U.2 hρ mq (mem_Fx_insert_Cs_iff.1 hq).1) 0) 2
    rw [e, th_upper_unipotent_three fieldNaturality_holds Y.odd W.2 hρ, th_upper_unipotent_three fieldNaturality_holds Y.odd U.2 hρ, show cr X A.t 1 (fun s => c (A.π s)) U = 0 from congrFun b0 U, show cr X A.t 1 (fun s => l (A.π s)) W = _ from hG W] at f
    simp [Matrix.mul_apply, Fin.sum_univ_three] at f
    have v := (mem_smul_and_ev_smul_eq_of_fixed hq U.2.1 (lw.1 q mq) (lw.2.1 U)).2
    rw [hG, ← v, e, localParameterAt, e'] at w
    rw [eq_sub_of_add_eq' f, ← norm_mul, sub_mul, ← PadicComplex.norm_extends]
    refine ultrametric_norm_sub_le_of_le_of_le w ?_
    rw [mul_assoc, mul_comm]
    exact norm_mul_le_mul_of_le_of_le ((norm_mul_le_mul_of_le_of_le ((k _ trivial).trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))) (open_norm_localParameterAt_le_radius m)).trans (by rw [mul_comm]; exact r1.2)) le_rfl
  obtain ⟨q, a, e⟩ := cj
  have g := fun f => ev_smul_apply_of_fixes_c (f := f) V.2.1 (mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 a.1))
  have e1 := g _ V.2.2.1
  have e2 := g _ (s0_val u V u.2.1.1).1
  rw [e, mem_Fx_singleton_iff.1 (A.mp.ft a.1)] at e1
  rw [e, u.2.2.1 q a] at e2
  refine ⟨r, b, ?_⟩
  simp only [Cu.LayerPlaceCondition, Cu.IsNearbyPlace, IsSheetOverDisc, PadicSimpsonCocycles.SheetPlacesOverDisc, localParameterAt, e1] at u v ⊢
  exact ⟨⟨u.1, ⟨⟨V'.2.1, V'.2.2.1, e1 ▸ u.2.1.1.2.2⟩, e2 ▸ u.2.1.2⟩, u.2.2⟩, v⟩
end ProPGrothendieck.HyperbolicCurves

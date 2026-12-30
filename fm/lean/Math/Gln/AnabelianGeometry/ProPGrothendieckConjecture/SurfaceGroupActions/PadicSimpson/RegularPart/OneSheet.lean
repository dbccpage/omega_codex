import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.RegularPart.SimpleZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.PlaneCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)}
theorem norm_sub_le_max_ultrametric {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] (x y z : E) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  simpa only [dist_eq_norm] using IsUltrametricDist.dist_triangle_max x y z
theorem norm_aeval_sub_aeval_zero_lt_one (g : Polynomial ℤ) {x : Qb p} (h : ‖x‖ < 1) : ‖Polynomial.aeval x g - Polynomial.aeval 0 g‖ < 1 := by
  induction g using Polynomial.induction_on with
  | C a => simp
  | add a b k l => rw [map_add, map_add, add_sub_add_comm]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt k l)
  | monomial n a _ =>
    simp only [map_mul, map_pow, Polynomial.aeval_X, eq_intCast, map_intCast, zero_pow n.succ_ne_zero, mul_zero, sub_zero, norm_mul, norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one _ a) (by positivity) (pow_lt_one₀ (norm_nonneg _) h n.succ_ne_zero)
theorem mem_chart_Z_of_norm_le {c : AnnulusChart X} {x y : Qb p} (h : x ∈ c.Z) (l : ‖x‖ ≤ ‖y‖) (k : ‖y‖ < 1) : y ∈ c.Z := by
  refine ⟨h.1.trans l, k.le, (norm_eq_of_norm_sub_lt_left₂ ?_).trans h.2.2⟩
  rw [h.2.2]
  exact (norm_sub_le_max_ultrametric _ _ _).trans_lt (max_lt (norm_aeval_sub_aeval_zero_lt_one _ (l.trans_lt k)) (by rw [norm_sub_rev]; exact norm_aeval_sub_aeval_zero_lt_one _ k))
theorem chart_subset_circle_of_meets_disc (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) {c : AnnulusChart X} {a z w v : Qb p} {ρ : ℝ} (h : IsNearestPoint t B c a) (y : c.Y0 ⊆ X.PP t Bᶜ) (wB : w ∈ B) (vB : v ∈ B)
    (hw : ‖w - z‖ = ρ) (hv : ‖v - z‖ < ρ) {U : X.ValuationRings} (u : U ∈ c.Y0) (l : ‖X.ev U t - z‖ < ρ) : c.Y ⊆ X.PP t {x | ‖x - w‖ = ρ} := by
  obtain ⟨-, ⟨b, e⟩, nr⟩ := h
  have r0 : 0 < ρ := (norm_nonneg _).trans_lt l
  have ua : ‖X.ev U t - a‖ < ρ := (nr U u v vB).trans_lt ((norm_sub_le_max_ultrametric _ z _).trans_lt (max_lt l (by rwa [norm_sub_rev])))
  have wa : ‖w - a‖ = ρ := (norm_eq_of_norm_sub_lt_left₂ (by
    rw [sub_sub_sub_cancel_left, hw]; exact (norm_sub_le_max_ultrametric _ _ _).trans_lt (max_lt (by rwa [norm_sub_rev]) l))).trans hw
  have w0 : w - a ≠ 0 := norm_pos_iff.1 (wa ▸ r0)
  have b0 : b ≠ 0 := fun o => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, by rcases e with e | e <;> simp [e, o]⟩)
  have b1 := norm_pos_iff.2 b0
  have no : ∀ T ∈ c.Z, T ≠ 0 → ∃ W ∈ c.Y0, X.ev W (c.τ 0) = T ∧ X.ev W t ≠ w := fun T m n => by
    obtain ⟨W, k1, k2, rfl⟩ := (((ev p X hp).2 _ c.tr).2.1 T).1
    exact ⟨W, ⟨k1, k2, m, n⟩, rfl, fun o => (y ⟨k1, k2, m, n⟩).2.2 (o ▸ wB)⟩
  intro W m
  suffices k : t ∈ W ∧ ‖X.ev W t - a‖ ≤ ρ ∧ (W ∈ c.Y0 ∨ X.ev W t - a = 0) by
    refine ⟨m.1, k.1, le_antisymm ((norm_sub_le_max_ultrametric _ a _).trans (max_le k.2.1 (by rw [norm_sub_rev, wa]))) (wa.ge.trans ((norm_sub_le_max_ultrametric _ (X.ev W t) _).trans (max_le (norm_sub_rev _ _).le ?_)))⟩
    exact k.2.2.elim (fun o => nr W o w wB) fun o => by rw [o, norm_zero]; exact norm_nonneg _
  rcases e with e | e
  · have val : ∀ W ∈ c.Y, t ∈ W ∧ X.ev W t - a = b * X.ev W (c.τ 0) := fun W m => by
      have k := mul_mem (c_mem_valuationSubring m.1 b) m.2.1
      rw [e, place_ev_add m.1 (c_mem_valuationSubring m.1 a) k, placeValue_const m.1, place_ev_c_mul m.1 b m.2.1, add_sub_cancel_left]
      exact ⟨add_mem (c_mem_valuationSubring m.1 a) k, rfl⟩
    refine ⟨(val W m).1, not_lt.1 fun o => ?_, or_iff_not_imp_right.2 fun o => ⟨m.1, m.2.1, m.2.2, fun q => o (by rw [(val W m).2, q, mul_zero])⟩⟩
    rw [(val W m).2, norm_mul] at o
    rw [(val U (Y0_subset_Y u)).2, norm_mul] at ua
    obtain ⟨W', k1, k2, k3⟩ := no ((w - a) / b) (mem_chart_Z_of_norm_le u.2.2.1 (by rw [norm_div, wa, le_div_iff₀' b1]; exact ua.le)
      (by rw [norm_div, wa, div_lt_one b1]; exact o.trans_le (mul_le_of_le_one_right b1.le m.2.2.2.1))) (div_ne_zero w0 b0)
    have := (val W' (Y0_subset_Y k1)).2
    rw [k2, mul_div_cancel₀ _ b0, sub_left_inj] at this
    exact k3 this
  · have val : ∀ W ∈ c.Y0, X.ev W t - a = b / X.ev W (c.τ 0) := fun W m => by
      have k := div_mem_and_ev_div m.1 (c_mem_valuationSubring m.1 b) m.2.1 m.2.2.2
      rw [e, place_ev_add m.1 (c_mem_valuationSubring m.1 a) k.1, placeValue_const m.1, k.2, placeValue_const m.1, add_sub_cancel_left]
    rw [val U u, norm_div, div_lt_iff₀ (norm_pos_iff.2 u.2.2.2)] at ua
    have o : ‖b‖ / ρ < ‖X.ev W (c.τ 0)‖ := not_le.1 fun o => by
      obtain ⟨W', k1, k2, k3⟩ := no (b / (w - a)) (mem_chart_Z_of_norm_le m.2.2 (by rwa [norm_div, wa])
        (by rw [norm_div, wa, div_lt_one r0]; exact ua.trans_le (mul_le_of_le_one_right r0.le u.2.2.1.2.1))) (div_ne_zero b0 w0)
      have := val W' k1
      rw [k2, div_div_cancel₀ b0, sub_left_inj] at this
      exact k3 this
    have o' := (div_pos b1 r0).trans o
    have m0 : W ∈ c.Y0 := ⟨m.1, m.2.1, m.2.2, norm_pos_iff.1 o'⟩
    refine ⟨(y m0).2.1, ?_, .inl m0⟩
    rw [val W m0, norm_div, div_le_iff₀ o', ← div_le_iff₀' r0]
    exact o.le
theorem exists_notMem_on_circle_and_in_disc {F : Set (Qb p)} (f : F.Finite) (z : Qb p) {ρ : Qb p} (h : ρ ≠ 0) : (∃ w ∉ F, ‖w - z‖ = ‖ρ‖) ∧ ∃ v ∉ F, ‖v - z‖ < ‖ρ‖ := by
  have k : ∀ y, ∃ v ∉ F, ‖v - y‖ < ‖ρ‖ := fun y => by
    obtain ⟨v, a, b⟩ := (infinite_of_mem_nhds y (Metric.ball_mem_nhds y (norm_pos_iff.2 h))).exists_notMem_finite f
    exact ⟨v, b, mem_ball_iff_norm.1 a⟩
  refine ⟨(k (z + ρ)).imp fun w a => ⟨a.1, norm_eq_of_norm_sub_lt_left₂ ?_⟩, k z⟩
  rw [norm_sub_rev, sub_sub]; exact a.2
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B B' : Set (Qb p)} {J : Subgroup X.Au} {l c c' : X.Au → ℂ_[p]} {G : X.Ω} (h : H3 t B J l c c' G)
include h
theorem h3_of_subset_finite (s : B ⊆ B') (f : B'.Finite) : H3 t B' J l c c' G := by
  have m : X.PP t B'ᶜ ⊆ X.PP t Bᶜ := PP_mono (Set.compl_subset_compl.2 s)
  obtain ⟨⟨a1, -, a3, a4, a5, a6, a7⟩, a, b, d, e, ⟨g1, g2, g3⟩, k⟩ := h
  refine ⟨⟨a1, f, a3, a4, a5, a6, fun V o => a7 V (m o)⟩, a, b.mono s, d, e, ⟨g1, fun V o => g2 V (m o), fun V w w' o => ?_⟩, fun V o => k V (m o)⟩
  rcases o with ⟨o, rfl, rfl⟩ | o
  · by_cases q : X.ev V t ∈ B
    · exact g3 V _ _ (.inl ⟨⟨o.1, o.2.1, q⟩, rfl, rfl⟩)
    · exact mul_mem (sub_mem o.2.1 (c_mem_valuationSubring o.1 _)) (g2 V ⟨o.1, o.2.1, q⟩)
  · exact g3 V _ _ (.inr o)
theorem cocycles_vanish_on_stabilizer {W : X.ValuationRings} (m : W ∈ X.PP t Bᶜ) {s : X.Au} (a : s ∈ J) (e : s • W = W) : l s = 0 ∧ c s = 0 ∧ c' s = 0 := by
  have := (h.1.2.2.2.2.2.2 W m s (re_le h.1 h.2.1 a) e).2
  exact ⟨by simpa using congrFun (congrFun this 1) 0, by simpa using congrFun (congrFun this 0) 2, by simpa using congrFun (congrFun this 1) 2⟩
theorem rg_of_ev_ne_zero (km : KummerCocyclesFixedFields) (cg : InertiaGeneration) (hp : p ≠ 2) {W : X.ValuationRings} (r : PoleOrUnramifiedAt t B J c c' G W) (n : W ∈ X.PP t Bᶜ → X.ev W t ∈ B' → X.ev W G ≠ 0) : PoleOrUnramifiedAt t B' J c c' G W := by
  rintro w w' (⟨o, rfl, rfl⟩ | o)
  · by_cases q : X.ev W t ∈ B
    · exact r _ _ (.inl ⟨⟨o.1, o.2.1, q⟩, rfl, rfl⟩)
    have m : W ∈ X.PP t Bᶜ := ⟨o.1, o.2.1, q⟩
    have u := (valuation_eq_one_iff_mem_and_ev_ne_zero o.1).2 ⟨h.2.2.2.2.2.1.2.1 W m, n m o.2.2⟩
    refine .inr ⟨⟨fun s a => ?_, ?_, fun w a b => ?_⟩, fun s a e => (cocycles_vanish_on_stabilizer h m a e).2⟩
    · have := mem_Fx_insert_Cs_iff.1 (re_le h.1 h.2.1 a)
      rw [map_mul, map_sub, this.1, this.2, h.2.2.2.2.2.1.1 s a]
    · rw [map_mul, u, mul_one]; exact valuation_sub_placeValue_lt_one o.1 o.2.1
    · rw [map_mul, u, mul_one]; exact valuation_le_parameter_of_unramified km cg hp h.1 h.2.1 m a b
  · exact r _ _ (.inr o)
theorem regularPart_on_one_sheet (w0 : W0) (re : RestrictionSmallCharts) (sg : LevelZeroOnSheet) (b1 : B1) (hp : p ≠ 2) {η δ : ℝ} (e0 : 0 < η) {V : X.ValuationRings} {ρ w : Qb p} {b : X.Ω} (z : IsSimpleZeroWithSmallJets t B J l c c' G η δ V ρ b) (hw : ‖w - X.ev V t‖ = ‖ρ‖)
    {i : Fin 3} (hi : i ≠ 2) : ∃ ψ : X.ValuationRings → ℂ_[p], ∀ (k : AnnulusChart X) (M : CompletedChartRing k) (I : Prop), (I → k.Y ⊆ X.PP t {x | ‖x - w‖ = ‖ρ‖}) → (∃ a b : Qb p, t = X.c a + X.c b * k.τ 0 ∨ t = X.c a + X.c b / k.τ 0) →
    ∃ ε a : M.A, ∀ W : k.Y, (I ∧ W.1 ∈ SheetPlacesOverDisc X t V ρ b → M.e W ε = 1 ∧ M.e W a = ψ W ∧ (‖ρ‖ ≤ ‖X.ev W t - X.ev V t‖ → ‖b3 t l c c' i W / X.ev W G - ψ W‖ ≤ p ^ 6 * δ / η)) ∧
      (¬ (I ∧ W.1 ∈ SheetPlacesOverDisc X t V ρ b) → M.e W ε = 0) := by
  classical
  obtain ⟨-, c1, c2⟩ := circle_charts_with_derivation_of_base w0 p X hp t h.1.1
  obtain ⟨q, q1, q2⟩ := c1 w ρ z.1.1
  obtain ⟨-, q3, q4, -⟩ := c2 q w ρ q1 q2
  obtain ⟨N⟩ := w0.mo p X hp q
  have r := h.1
  obtain ⟨ε, hε⟩ := (sg p X hp q N t B J V ρ b).1 ⟨z.1, h.2.1, ⟨r.1, r.2.1, r.2.2.1, rfl, fun _ _ _ _ => by simp,
    fun ε e => (r.2.2.2.2.2.1 ε e).imp fun _ a => ⟨a.1, fun s m => ⟨(a.2 s m).1, fun i => i.elim0⟩⟩, fun V m s a b => ⟨(r.2.2.2.2.2.2 V m s a b).1, rfl⟩⟩, w, ρ, hw.le, le_rfl, q2⟩
  obtain ⟨a, ha⟩ := b1 p X hp q N t B J l c c' G η δ V ρ b ε w h e0 z q1 q2 (q4 ▸ ⟨z.1.2.1.1.1, z.1.2.1.1.2.1, (norm_sub_rev _ _).trans hw⟩) hε i hi
  refine ⟨fun W => if m : W ∈ q.Y then N.e ⟨W, m⟩ a else 0, fun k M I y e => ?_⟩
  by_cases o : I
  swap
  · exact ⟨0, 0, fun W => ⟨fun m => (o m.1).elim, fun _ => map_zero _⟩⟩
  have y' : k.Y ⊆ q.Y := q4 ▸ y o
  obtain ⟨R, hR⟩ := (re p X hp).1 q k N M y' fun f m W mw s hs => m W (q3 ▸ y' (Y0_subset_Y mw)) s (by rwa [← fixer_insert_eq_of_affine_or_inverse_parameter r.1 q ⟨w, ρ, .inl q2⟩, fixer_insert_eq_of_affine_or_inverse_parameter r.1 k e])
  refine ⟨R ε, R a, fun W => ⟨fun m => ⟨by rw [hR, (hε.2 _).1 m.2], by beta_reduce; rw [hR, dif_pos], fun u => ?_⟩, fun m => by rw [hR, (hε.2 _).2 fun u => m ⟨o, u⟩]⟩⟩
  beta_reduce
  rw [dif_pos (y' W.2)]
  exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left u (norm_nonneg _)).trans (ha ⟨W, y' W.2⟩ m.2)) (norm_pos_iff.2 z.1.1)
end
theorem lp_b3 : W0 → BoundaryPlacesOnCharts → NormOffFiniteFibres → KummerCocyclesFixedFields → InertiaGeneration → ChartReductionStatement → RestrictionSmallCharts → LevelZeroOnSheet → B1 → B2 → B3 := by
  intro w0 pc yi km cg cn re sg b1 b2 p _ X hp t B J l c c' G η δ n V ρ b h e0 d0 zr dj rg zs i hi
  classical
  have ev := w0.ev
  have ht := h.1.1
  have le := re_le h.1 h.2.1
  have C0 : 0 < (p : ℝ) ^ 6 * δ / η := by have := (Fact.out : p.Prime).pos; positivity
  have pts := fun j => exists_notMem_on_circle_and_in_disc (Set.finite_range fun j => X.ev (V j) t) (X.ev (V j) t) (zr j).1.1
  choose w w1 w2 using fun j => (pts j).1
  choose v v1 v2 using fun j => (pts j).2
  choose ψ hψ using fun j => regularPart_on_one_sheet h w0 re sg b1 hp e0 (zr j) (w2 j) hi
  generalize (p : ℝ) ^ 6 * δ / η = C at C0 hψ ⊢
  obtain ⟨B', hB⟩ : ∃ B', B' = B ∪ (Set.range w ∪ Set.range v) := ⟨_, rfl⟩
  have sB : B ⊆ B' := hB ▸ Set.subset_union_left
  have mB : X.PP t B'ᶜ ⊆ X.PP t Bᶜ := PP_mono (Set.compl_subset_compl.2 sB)
  have h' := h3_of_subset_finite h sB (hB ▸ h.1.2.1.union ((Set.finite_range w).union (Set.finite_range v)))
  have zz : ∀ W ∈ X.PP t Bᶜ, X.ev W G = 0 → ∃ j, W ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j) ∧ X.ev W t = X.ev (V j) t ∧ W.valuation G = W.valuation (t - X.c (X.ev W t)) := fun W m e => by
    obtain ⟨j, s, a, q⟩ := zs W m e
    have q' : s⁻¹ • V j = W := inv_smul_eq_iff.2 q.symm
    have f := mem_Fx_insert_Cs_iff.1 (le a)
    have e1 : X.ev W t = X.ev (V j) t := q ▸ (mem_smul_and_ev_smul_eq_of_fixed (le a) m.1 f.1 m.2.1).2.symm
    refine ⟨j, q' ▸ smul_mem_sp_of_sh_of_le_fx_insert (zr j).1 le (inv_mem a) (zr j).1.2.1, e1, le_antisymm (valuation_le_parameter_of_unramified km cg hp h.1 h.2.1 m h.2.2.2.2.2.1.1
      ((ev_eq_zero_iff_valuation_lt_one m.1 (h.2.2.2.2.2.1.2.1 W m)).1 e)) ((div_mem_iff_valuation_le h.2.2.2.2.1).1 ((apply_mem_smul_valuationSubring_iff (s := s)).1 ?_))⟩
    rw [map_div₀, map_sub, f.1, f.2, h.2.2.2.2.2.1.1 s a, q, e1]
    exact simple_zero_of_norm_lower_bound ev km cg hp h.1 h.2.1 (zr j).1 e0 h.2.2.2.2.2.1.1 h.2.2.2.2.2.1.2.1 (zr j).2.2.1
  have rg' : ∀ W, PoleOrUnramifiedAt t B' J c c' G W := fun W => rg_of_ev_ne_zero h km cg hp (rg W) fun m o e => by
    obtain ⟨j, -, q, -⟩ := zz W m e
    rcases hB ▸ o with o | ⟨a, o⟩ | ⟨a, o⟩
    exacts [m.2.2 o, w1 a ⟨j, (o.trans q).symm⟩, v1 a ⟨j, (o.trans q).symm⟩]
  have uq : ∀ {j m W}, W ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j) → W ∈ SheetPlacesOverDisc X t (V m) (ρ m) (b m) → j = m := fun a a' => by_contra fun o => Set.disjoint_left.1 (dj o) a a'
  obtain ⟨φ, φ1, φ2⟩ : ∃ φ : X.ValuationRings → ℂ_[p], (∀ W j, W ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j) → ‖X.ev W t - X.ev (V j) t‖ < ‖ρ j‖ → φ W = ψ j W) ∧
      ∀ W, (∀ j, W ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j) → ‖ρ j‖ ≤ ‖X.ev W t - X.ev (V j) t‖) → φ W = b3 t l c c' i W / X.ev W G := by
    refine ⟨fun W => if o : ∃ j, W ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j) ∧ ‖X.ev W t - X.ev (V j) t‖ < ‖ρ j‖ then ψ o.choose W else b3 t l c c' i W / X.ev W G, fun W j a a' => ?_,
      fun W a => dif_neg fun ⟨j, o⟩ => o.2.not_ge (a j o.1)⟩
    have o : ∃ j, W ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j) ∧ ‖X.ev W t - X.ev (V j) t‖ < ‖ρ j‖ := ⟨j, a, a'⟩
    beta_reduce
    rw [dif_pos o, uq o.choose_spec.1 a]
  obtain ⟨m, k, co, ne⟩ := cn p X hp t B' ht h'.1.2.1 h'.2.2.1
  have ch : ∀ x, ∃ (M : CompletedChartRing (k x)) (A : M.A), ∀ W : (k x).Y, (W.1 ∈ (k x).Y0 → ‖φ W - M.e W A‖ ≤ C) ∧ ∀ s ∈ J, s • W.1 = W.1 → l s ≠ 0 → M.e W A = nv l c c' s i := fun x => by
    obtain ⟨M⟩ := w0.mo p X hp (k x)
    obtain ⟨a, ne⟩ := ne x
    have y : (k x).Y0 ⊆ X.PP t B'ᶜ := co.2.2.2.1 ▸ Set.subset_iUnion (fun x => (k x).Y0) x
    obtain ⟨I, hI⟩ : ∃ I : Fin n → Prop, ∀ j, I j ↔ ∃ U ∈ (k x).Y0, ‖X.ev U t - X.ev (V j) t‖ < ‖ρ j‖ := ⟨_, fun _ => Iff.rfl⟩
    choose ε u hu using fun j => hψ j (k x) M (I j) (fun o => ((hI j).1 o).elim fun U o => chart_subset_circle_of_meets_disc ev hp ht ne y (hB ▸ .inr (.inl ⟨j, rfl⟩)) (hB ▸ .inr (.inr ⟨j, rfl⟩)) (w2 j) (v2 j) o.1 o.2) (co.2.1 x)
    have s1 : ∀ (W : (k x).Y) j (f : Fin n → M.A), I j ∧ W.1 ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j) → M.e W (∑ j, ε j * f j) = M.e W (f j) := fun W j f o => by
      rw [map_sum, Finset.sum_eq_single j (fun a _ q => by rw [map_mul, (hu a W).2 fun o' => q (uq o'.2 o.2), zero_mul]) (by simp), map_mul, ((hu j W).1 o).1, one_mul]
    have s2 : ∀ (W : (k x).Y) (f : Fin n → M.A), (¬ ∃ j, I j ∧ W.1 ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j)) → M.e W (∑ j, ε j * f j) = 0 := fun W f o => by
      rw [map_sum]; exact Finset.sum_eq_zero fun a _ => by rw [map_mul, (hu a W).2 fun o' => o ⟨a, o'⟩, zero_mul]
    obtain ⟨E, E1, E2⟩ : ∃ E : M.A, (∀ W : (k x).Y, (∃ j, I j ∧ W.1 ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j)) → M.e W E = 0) ∧ ∀ W : (k x).Y, (¬ ∃ j, I j ∧ W.1 ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j)) → M.e W E = 1 :=
      ⟨1 - ∑ j, ε j * 1, fun W ⟨j, o⟩ => by rw [map_sub, s1 W j _ o, sub_self], fun W o => by rw [map_sub, s2 W _ o, sub_zero, map_one]⟩
    obtain ⟨g, hg⟩ := b2 p X hp (k x) M t B' J l c c' G a E h' ne y (M.inj fun W => by
      rw [map_mul]; exact (em _).elim (fun o => by rw [E1 W o, mul_zero]) fun o => by rw [E2 W o, mul_one]) (fun s hs => M.inj fun W => by
        rw [e_smul_eq_of_mem_fx_Cs M (h.1.2.2.1 hs) ⟨s.1⁻¹ • W.1, smul_mem_Y_of_mem_G (inv_mem s.2) W.2⟩ W (by simp)]
        refine (em _).elim (fun o => (E1 _ (o.imp fun j o => ⟨o.1, smul_mem_sp_of_sh_of_le_fx_insert (zr j).1 le (inv_mem hs) o.2⟩)).trans (E1 W o).symm) fun o => (E2 _ fun o' => o (o'.imp fun j o => ⟨o.1, ?_⟩)).trans (E2 W o).symm
        simpa using smul_mem_sp_of_sh_of_le_fx_insert (zr j).1 le hs o.2) (fun W _ => rg' W) (fun W m e => by
      obtain ⟨j, q1, q2, q3⟩ := zz W (mB (y m)) e
      exact ⟨E1 W ⟨j, (hI j).2 ⟨W, m, by rw [q2, sub_self, norm_zero]; exact norm_pos_iff.2 (zr j).1.1⟩, q1⟩, q3⟩) i hi
    refine ⟨M, E * g + ∑ j, ε j * u j, fun W => ?_⟩
    rw [map_add, map_mul]
    by_cases o : ∃ j, I j ∧ W.1 ∈ SheetPlacesOverDisc X t (V j) (ρ j) (b j)
    · rw [E1 W o, zero_mul, zero_add]
      obtain ⟨j, o⟩ := o
      rw [s1 W j _ o, ((hu j W).1 o).2.1]
      refine ⟨fun _ => ?_, fun s hs e q => (q (cocycles_vanish_on_stabilizer h (mem_pp_compl_of_mem_sp (zr j).1 o.2) hs e).1).elim⟩
      rcases lt_or_ge ‖X.ev W t - X.ev (V j) t‖ ‖ρ j‖ with q | q
      · rw [φ1 W j o.2 q, sub_self, norm_zero]; exact C0.le
      · rw [φ2 W fun a o' => uq o.2 o' ▸ q]; exact ((hu j W).1 o).2.2 q
    · rw [E2 W o, one_mul, s2 W _ o, add_zero]
      refine ⟨fun m => ?_, (hg W (E2 W o)).2⟩
      rw [(hg W (E2 W o)).1 m, φ2 W fun j o' => not_lt.1 fun q => o ⟨j, (hI j).2 ⟨W, m, q⟩, o'⟩, sub_self, norm_zero]
      exact C0.le
  choose M A hA using ch
  have S := w0.s1 p X hp t B' m k φ C co fun x => by
    obtain ⟨f, f1, f2⟩ := exists_mem_Rb_norm_sub_j_le (M x) (A x) C0
    refine ⟨f, f1.2, fun W m => (norm_sub_le_max_ultrametric _ _ _).trans (max_le ((hA x ⟨W, Y0_subset_Y m⟩).1 m) ?_)⟩
    rw [← (M x).ej f f1 ⟨W, Y0_subset_Y m⟩, ← map_sub]
    exact (norm_e_le_norm _ _ _).trans f2
  obtain ⟨z, hz⟩ := h'.1.2.1.exists_notMem
  obtain ⟨U, u1, u2, rfl⟩ := (((ev p X hp).2 t ht).2.1 z).1
  refine ⟨φ U, fun W m q => ?_, fun W pl s hs e q => ?_⟩
  · rw [← φ2 W fun j _ => (q j).le]
    refine S W ⟨m.1, m.2.1, fun o => ?_⟩ U ⟨u1, u2, hz⟩
    rcases hB ▸ o with o | ⟨a, o⟩ | ⟨a, o⟩
    exacts [m.2.2 o, (q a).ne' (o ▸ w2 a), (q a).not_gt (o ▸ v2 a)]
  · obtain ⟨x, m⟩ : ∃ x, W ∈ (k x).Y := by
      by_cases o : t ∈ W
      · exact pc p X hp t B' m k co W _ _ (.inl ⟨⟨pl, o, sB (by_contra fun o' => q (cocycles_vanish_on_stabilizer h ⟨pl, o, o'⟩ hs e).1)⟩, rfl, rfl⟩)
      · exact pc p X hp t B' m k co W _ _ (.inr ⟨pl, o, rfl, rfl⟩)
    rw [← (hA x ⟨W, m⟩).2 s hs e q, ← (M x).ek ⟨W, m⟩ (φ U), ← map_sub]
    refine (norm_e_le_norm _ _ _).trans (yi p X hp (k x) (M x) _ C ((eventually_cofinite_ne 0).mono fun z o W e => ?_))
    have m : W.1 ∈ (k x).Y0 := ⟨W.2.1, W.2.2.1, W.2.2.2, fun q => o (e ▸ q)⟩
    rw [map_sub, (M x).ek]
    exact (norm_sub_le_max_ultrametric _ (φ W) _).trans (max_le (by rw [norm_sub_rev]; exact (hA x W).1 m) (S W (co.2.2.2.1 ▸ Set.mem_iUnion.2 ⟨x, m⟩) U ⟨u1, u2, hz⟩))
end ProPGrothendieck.PadicSimpsonCocycles

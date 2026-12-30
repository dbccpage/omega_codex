import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.PointSeparation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.IdempotentDivisibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.OpenCocycle

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c) (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (hg : c.g = Polynomial.X)
include ev hp hg
theorem ge_max (gm : MaximumPrinciple₂) {S : Set X.Ω} (o : S ⊆ c.UnramifiedElements) (st : c.IsFiniteStableSet S) (m : Ideal M.A) [hm : m.IsPrime] {s : c.G} (hs : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (n : s.1 ∉ X.PointwiseFixingSubgroup S) :
    ∃ b : M.A, (∀ g : c.G, g.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → g.1 ∈ X.PointwiseFixingSubgroup S → g • b = b) ∧ s • b - b ∉ m := by
  by_contra! all
  replace hs := mem_fx_insert_tau_iff.2 ⟨s.2, hs⟩
  let D : Subring X.Ω := boundedUnramifiedSubring c ⊓ FixedPoints.subring X.Ω (X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃ ∪ S))
  have hD : ∀ {f}, f ∈ D ↔ f ∈ c.Rb ∧ ∀ g ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃ ∪ S), g f = f := ⟨fun h => ⟨h.1, fun g a => h.2 ⟨g, a⟩⟩, fun h => ⟨h.1, fun g => h.2 g g.2⟩⟩
  have sD : ∀ σ ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), ∀ f ∈ D, σ f ∈ D := fun σ a f h => hD.2 ⟨boundedUnramifiedSubring_smul (mem_fx_insert_tau_iff.1 a).1 h.1, fun g k => by
    rw [Fx_union_eq_inf] at k
    have := (hD.1 h).2 (σ⁻¹ * g * σ⁻¹⁻¹) (Fx_union_eq_inf _ S ▸ ⟨Subgroup.mul_mem _ (mul_mem (inv_mem a) k.1) (inv_mem (inv_mem a)), conj_mem_Fx_of_St c st (inv_mem (mem_fx_insert_tau_iff.1 a).1) k.2⟩)
    exact σ.symm_apply_eq.1 this⟩
  have im : ∀ f ∈ D, M.j (s.1 f - f) ∈ m := fun f h => by
    rw [boundedUnramifiedMap_sub M (sD _ hs f h).1 h.1, ← smul_j_eq_j_apply M s h.1]
    exact all _ fun g a b => by rw [smul_j_eq_j_apply M g h.1, (hD.1 h).2 g (Fx_union_eq_inf _ S ▸ ⟨mem_fx_insert_tau_iff.2 ⟨g.2, a⟩, b⟩)]
  obtain ⟨V0, v0⟩ := chart_Y0_nonempty c ev hp
  obtain ⟨b0, r0, f0, n0⟩ := ge_sep ev hp gm o v0 hs n
  have d0 := hD.2 ⟨r0, f0⟩
  obtain ⟨z, z1, zm, -⟩ := ge_zero M ev hp hg m (D.sub_mem (sD _ hs _ d0) d0).1 (fun e => n0 (by rw [sub_eq_zero.1 e])) (im _ d0)
  obtain ⟨V, v⟩ := placesOver_point_nonempty (c := c) ev hp z
  have y : V ∈ c.Y := ⟨v.1, v.2.1, (ge_z hg).2 ((show X.ev V (c.τ 0) = z from v.2.2) ▸ z1)⟩
  let jD : D →+* M.A := (boundedUnramifiedMap M).comp (Subring.inclusion inf_le_left)
  let G := X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃)
  have := finiteIndex_Fx_subgroupOf ev hp c.tr (J := G) (fun g a => (mem_fx_insert_tau_iff.1 a).1) st.1
  let P : G ⧸ (X.PointwiseFixingSubgroup S).subgroupOf G → Ideal D := fun q =>
    RingHom.ker ((M.e ⟨V, y⟩).comp ((MulSemiringAction.toRingHom c.G M.A ⟨q.out.1, (mem_fx_insert_tau_iff.1 q.out.2).1⟩).comp jD))
  have hP : ∀ q (x : D), x ∈ P q ↔ X.ev V (q.out.1 x) = 0 := fun q x => by
    show M.e ⟨V, y⟩ ((⟨q.out.1, (mem_fx_insert_tau_iff.1 q.out.2).1⟩ : c.G) • M.j x) = 0 ↔ _
    rw [smul_j_eq_j_apply M _ x.2.1, model_eval_map_eq_algebraMap_eval M (sD _ q.out.2 _ x.2).1, map_eq_zero]
  obtain ⟨q, -, le⟩ := (Ideal.subset_union_prime_finite (f := P) Set.finite_univ (1 : G) (1 : G) (fun q _ _ _ => RingHom.ker_isPrime _) (I := m.comap jD)).1 fun x hx => by
    have : ∃ σ ∈ G, X.ev V (σ x) = 0 := by
      by_cases e : x.1 = 0
      · exact ⟨1, one_mem _, by rw [e, map_zero, place_ev_zero v.1]⟩
      obtain ⟨z', -, a, b⟩ := ge_zero M ev hp hg m x.2.1 e hx
      refine b V (by_contra fun k => hm.ne_top (m.eq_top_of_isUnit_mem (m.sub_mem a zm) ?_))
      rw [sub_sub_sub_cancel_left, ← map_sub, ← coe_Qb_sub]
      exact IsUnit.map M.k (IsUnit.map (algebraMap (Qb p) ℂ_[p]) (Ne.isUnit fun e => k (sub_eq_zero.1 e ▸ v)))
    obtain ⟨σ, a, b⟩ := this
    obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul ((X.PointwiseFixingSubgroup S).subgroupOf G) ⟨σ, a⟩
    refine Set.mem_biUnion (Set.mem_univ (QuotientGroup.mk ⟨σ, a⟩)) ((hP _ x).2 ?_)
    rw [e]
    show X.ev V (σ (g.1.1 x)) = 0
    rwa [(hD.1 x.2).2 _ (Fx_union_eq_inf _ S ▸ ⟨g.1.2, g.2⟩)]
  have a := q.out.2
  obtain ⟨b, r, f, k⟩ := ge_sep ev hp gm o (ge_y0 hg y) (mul_mem (mul_mem a hs) (inv_mem a)) fun e => n ((st_conj st (mem_fx_insert_tau_iff.1 a).1 _).1 e)
  have d := sD _ (inv_mem a) _ (hD.2 ⟨r, f⟩)
  have := (hP q ⟨_, D.sub_mem (sD _ hs _ d) d⟩).1 (le (im _ d))
  rw [map_sub, place_ev_sub v.1 (mem_valuationSubring_of_mem_chart_ring (sD _ a _ (sD _ hs _ d)).1 y) (mem_valuationSubring_of_mem_chart_ring (sD _ a _ d).1 y), sub_eq_zero] at this
  exact k (this.trans (congrArg _ (q.out.1.apply_symm_apply b)))
omit ev hp in
theorem ge_near {t B J V ρ b} (h : IsChartInSheetDisc t B J c V ρ b) {z : Qb p} (hz : ‖z‖ = 1) : ∃ W : c.Y, W.1 ∈ SheetPlacesOverDisc X t V ρ b ∧ X.ev W (c.τ 0) = z := by
  obtain ⟨sh, -, rc, a, r, h1, h2, e⟩ := h
  have r0 : r ≠ 0 := by
    rintro rfl
    exact rc.1 (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, by simp [e]⟩)
  obtain ⟨-, ⟨W, w, k⟩, -⟩ := sh.2.2.2.1 (a + r * z) (by
    rw [mem_closedBall_iff_norm, add_sub_right_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rwa [norm_mul, hz, mul_one])))
  have v := w.1.1
  have q : c.τ 0 = X.c r⁻¹ * (t - X.c a) := by rw [e, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ r0, map_one, one_mul]
  have m := sub_mem w.1.2.1 (c_mem_valuationSubring v a)
  have : X.ev W (c.τ 0) = z := by rw [q, place_ev_c_mul v _ m, place_ev_sub v w.1.2.1 (c_mem_valuationSubring v a), placeValue_const v, k, add_sub_cancel_left, inv_mul_cancel_left₀ r0]
  exact ⟨⟨W, v, q ▸ mul_mem (c_mem_valuationSubring v _) m, (ge_z hg).2 (this ▸ hz)⟩, w, this⟩
theorem not_parameter_sub_const_dvd_idempotent {t B J V ρ b ε} (h : ChartRingElementCondition t B J c M V ρ b ε) {z : ℂ_[p]} (hz : ‖z‖ = 1) : ¬ M.j (c.τ 0) - M.k z ∣ ε := by
  rintro ⟨x, e⟩
  have x0 : 0 < ‖x‖ + 1 := by positivity
  obtain ⟨y, d⟩ := (UniformSpace.Completion.denseRange_coe (α := Qb p)).exists_dist_lt z (inv_pos.2 x0)
  rw [dist_comm, dist_eq_norm] at d
  have : ‖(y : ℂ_[p])‖ = 1 := by
    have l := d.trans_le (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (norm_nonneg x)))
    rw [← sub_add_cancel (y : ℂ_[p]) z, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hz ▸ l.ne), hz, max_eq_right l.le]
  obtain ⟨W, w, k⟩ := ge_near hg h.1 ((norm_algebraMap_padicComplex y).symm.trans this)
  have := congrArg norm ((h.2 W).1 w)
  rw [e, map_mul, map_sub, M.ek, ge_T M ev hp, k, norm_mul, norm_one] at this
  have l := mul_le_mul d.le (re_e_le M W x) (norm_nonneg _) (inv_pos.2 x0).le
  rw [this, le_inv_mul_iff₀ x0] at l
  linarith
omit ev hp hg
theorem ge_le {t B J V ρ b} (h : IsChartInSheetDisc t B J c V ρ b) : J ≤ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃) := by
  obtain ⟨-, l, rc, a, r, -, -, e⟩ := h
  exact fixer_insert_eq_of_affine_or_inverse_parameter rc.1 c ⟨a, r, .inl e⟩ ▸ re_le rc l
theorem smul_mem_sheet_of_mem_chart_group {t B J V ρ b} (h : IsChartInSheetDisc t B J c V ρ b) {s : X.Au} (hs : s ∈ J) {W} (w : W ∈ SheetPlacesOverDisc X t V ρ b) : s • W ∈ SheetPlacesOverDisc X t V ρ b := by
  have l := re_le h.2.2.1 h.2.1 hs
  refine ⟨smul_mem_PP_of_mem_Fx_insert_Cs l w.1, ?_⟩
  have := ev_smul_apply_of_fixes_c w.1.1 (mem_Fx_insert_Cs_iff.1 l).2 ((h.1.2.2.2.1 _ w.1.2.2).2.2 W ⟨w.1.1, w.1.2.1, rfl⟩).1
  rw [h.1.2.2.1 s hs] at this
  exact this ▸ w.2
theorem ge_eps {t B J V ρ b ε} (h : ChartRingElementCondition t B J c M V ρ b ε) : ε * ε = ε ∧ ∀ s : c.G, s.1 ∈ J → s • ε = ε := by
  refine ⟨M.inj fun W => ?_, fun s hs => M.inj fun W => ?_⟩
  · by_cases w : W.1 ∈ SheetPlacesOverDisc X t V ρ b
    · rw [map_mul, (h.2 W).1 w, one_mul]
    · rw [map_mul, (h.2 W).2 w, zero_mul]
  · rw [e_smul_eq_of_mem_fx_Cs M (h.1.2.2.1.2.2.1 hs) ⟨s.1⁻¹ • W.1, smul_mem_Y_of_mem_G (inv_mem s.2) W.2⟩ W (by simp)]
    by_cases w : W.1 ∈ SheetPlacesOverDisc X t V ρ b
    · rw [(h.2 W).1 w, (h.2 _).1 (smul_mem_sheet_of_mem_chart_group h.1 (inv_mem hs) w)]
    · rw [(h.2 W).2 w, (h.2 _).2 fun k => w (by simpa using smul_mem_sheet_of_mem_chart_group h.1 hs k)]
end
theorem ge_core (w : W0) (fx : FX) (sg : LevelZeroOnSheet) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {c : AnnulusChart X} (M : CompletedChartRing c) {t B J V ρ b ε} {S : Set X.Ω} (hg : c.g = Polynomial.X)
    (h : ChartRingElementCondition t B J c M V ρ b ε) (o : S ⊆ c.UnramifiedElements) (st : c.IsFiniteStableSet S) (v : J.subgroupOf c.G → M.Aˣ) (hv : ∀ s t, (v (s * t)).1 = v s * s • (v t).1) (h1 : ∀ s, s.1.1 ∈ X.PointwiseFixingSubgroup S → v s = 1)
    (nv : ∀ s W, ‖M.e W (v s)‖ = 1) : ∃ g : M.A, (∀ s, v s * s • g = g) ∧ ∀ W : c.Y, W.1 ∈ SheetPlacesOverDisc X t V ρ b → ‖M.e W g‖ = 1 := by
  have ev := w.ev
  obtain ⟨ee, es⟩ := ge_eps M h
  replace es : ∀ s : J.subgroupOf c.G, s • ε = ε := fun s => es s.1 s.2
  have geo : ∀ s : J.subgroupOf c.G, s.1.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := fun s => h.1.2.2.1.2.2.1 s.2
  let i : J.subgroupOf c.G →* X.Au := c.G.subtype.comp (Subgroup.subtype _)
  let N := (X.PointwiseFixingSubgroup S).comap i
  have : Finite (_ ⧸ N) := st_fin st i fun s => s.1.2
  have := Fintype.ofFinite (_ ⧸ N)
  have : N.Normal := ⟨fun n a g => conj_mem_Fx_of_St c st g.1.2 a⟩
  have sep : ∀ m : Ideal M.A, m.IsMaximal → ∀ s ∉ N, ∃ b, (∀ n ∈ N, n • b = b) ∧ s • b - b ∉ m := fun m _ s a =>
    (ge_max M ev hp hg w.gm o st m (geo s) a).imp fun _ k => ⟨fun n a => k.1 n.1 (geo n) a, k.2⟩
  have s1 := span_twisted_invariants_eq_top sep (fun s => (v s).1) hv fun n a => by rw [h1 n a]; rfl
  have s2 := span_twisted_invariants_eq_top sep (fun s => (v s)⁻¹.1) (fun s t => Units.inv_eq_of_mul_eq_one_right (by
    rw [hv, mul_mul_mul_comm, ← smul_mul', Units.mul_inv, Units.mul_inv, smul_one, one_mul])) fun n a => by rw [h1 n a]; rfl
  have inv : ∀ a : M.A, (∀ s : J.subgroupOf c.G, s • a = a) → ∃ r, ModelElementCondition c M r ∧ ε * r = ε * a := fun a k =>
    (((sg p X hp c M t B J V ρ b).2 ε h).1 a fun s hs => congrArg (ε * ·) (k ⟨s, hs⟩)).imp fun _ k => ⟨k.1, k.2.1⟩
  have pr : ∀ g, (∀ s, (v s).1 * s • g = g) → ∀ k, (∀ s, (v s)⁻¹.1 * s • k = k) → ∃ r, ModelElementCondition c M r ∧ ε * r = ε * (g * k) := fun g a k d => inv _ fun s => by
    rw [smul_mul', ← one_mul (s • g * _), ← (v s).mul_inv, mul_mul_mul_comm, a s, d s]
  replace fx := (fx p X hp c M).2 hg
  obtain ⟨W0, w0, -⟩ := ge_near hg h.1 norm_one
  have e0 : ε ≠ 0 := fun e => by simpa [e] using (h.2 W0).1 w0
  have sp : ∀ (L : Set M.A) a, Ideal.span L = ⊤ → a ≠ 0 → ∃ g ∈ L, a * g ≠ 0 := fun L a l n => by
    by_contra! k
    have : Ideal.span L ≤ (Ideal.span {a}).annihilator := Ideal.span_le.2 fun g x => (Submodule.mem_annihilator_span_singleton _ _).2 (by rw [smul_eq_mul, mul_comm, k g x])
    exact n ((one_smul M.A a).symm.trans ((Submodule.mem_annihilator_span_singleton _ _).1 (this (l ▸ Submodule.mem_top))))
  obtain ⟨g, a, n⟩ := sp _ _ s1 e0
  obtain ⟨k, d, n⟩ := sp _ _ s2 n
  obtain ⟨r, gr, e⟩ := pr g a k d
  obtain ⟨l, u, hl, rfl, -⟩ := (fx r gr).2 fun z => n (by rw [mul_assoc, ← e, z, mul_zero])
  obtain ⟨g, a, x⟩ := ge_ind ee (fun z => M.j (c.τ 0) - M.k z) (‖·‖ = 1) {g | ∀ s, (v s).1 * s • g = g} _ (fun z _ => ge_nz M ev hp w.gm z) (fun g a z _ g' e s =>
    sub_eq_zero.1 (ge_nz M ev hp w.gm z _ (by
      have := congrArg (s • ·) e
      simp only [smul_mul', es] at this
      rw [show s • (M.j (c.τ 0) - M.k z) = _ from smul_parameter_sub_const_eq_self M ev hp (geo s) z] at this
      linear_combination e - v s * this + ε * a s))) s2 (fun g a k d z hz => by
    obtain ⟨r, gr, e⟩ := pr g a k d
    obtain ⟨y, a', -, -, rfl⟩ := (fx r gr).1 z hz
    exact ⟨_, a', (eq_or_ne y 0).imp (fun k => by rw [k, map_zero]) fun k => k.isUnit.map _, e.symm⟩) l hl g a
    ⟨ε * k * u⁻¹.1, by linear_combination u⁻¹.1 * e - ε * (l.map fun z => M.j (c.τ 0) - M.k z).prod * u.mul_inv⟩
  obtain ⟨r, gr, e⟩ := inv (∏ q : _ ⧸ N, q.out • g) fun s => by
    refine Eq.trans ?_ (ge_prod (fun s => s • g) (fun s n k => by
      have := a n
      rw [h1 n k, Units.val_one, one_mul] at this
      simp only [mul_smul, this]) s)
    simp only [Finset.smul_prod', mul_smul]
  have dv : r ∣ ε := by
    have : ∏ q : _ ⧸ N, q.out • g ∣ ∏ _q : _ ⧸ N, ε := Finset.prod_dvd_prod_of_dvd _ _ fun q _ =>
      es q.out ▸ map_dvd (MulSemiringAction.toRingHom _ M.A q.out) x
    replace this := mul_dvd_mul_left ε this
    rw [← e, Finset.prod_const, ← pow_succ', IsIdempotentElem.pow_succ_eq _ ee] at this
    exact (Dvd.intro_left _ rfl).trans this
  obtain ⟨l, u, hl, e', nu⟩ := (fx r gr).2 fun z => e0 (zero_dvd_iff.1 (z ▸ dv))
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz =>
    not_parameter_sub_const_dvd_idempotent M ev hp hg h (hl z hz) (((List.dvd_prod (List.mem_map_of_mem (f := fun z => M.j (c.τ 0) - M.k z) hz)).mul_right u.1).trans (e' ▸ dv))
  rw [List.map_nil, List.prod_nil, one_mul] at e'
  have pw : ∀ W : c.Y, W.1 ∈ SheetPlacesOverDisc X t V ρ b → ‖M.e W g‖ ^ Fintype.card (_ ⧸ N) = ‖r‖ := fun W k => by
    have := congrArg (M.e W) e
    rw [map_mul, map_mul, (h.2 W).1 k, one_mul, one_mul] at this
    rw [← nu W, ← e', this, map_prod, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun q _ => by rw [← one_mul ‖M.e W (_ • g)‖, ← nv q.out W, ← norm_mul, ← map_mul, a]
  have g0 : M.e W0 g ≠ 0 := fun z => by simpa [z, (h.2 W0).1 w0] using map_dvd (M.e W0) x
  refine ⟨M.k (M.e W0 g)⁻¹ * g, fun s => ?_, fun W k => ?_⟩
  · rw [smul_mul', show s • M.k _ = _ from ge_k M (geo s) _, mul_left_comm, a]
  · rw [map_mul, M.ek, norm_mul, norm_inv, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) Fintype.card_ne_zero).1 ((pw W k).trans (pw W0 w0).symm),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 g0)]
theorem lp_GE : W0 → FX → LevelZeroOnSheet → CircleLineUnitGenerator := by
  intro w fx sg p _ X hp c M t B J V ρ b ε u e₀ S hg h cc fS o nm eq
  obtain ⟨T, sT, st, oT⟩ := ((w.ku p X hp c).2.1 S fS).1
  obtain ⟨ee, es⟩ := ge_eps M h
  have un : ∀ a : M.A, (∀ W, ‖M.e W a‖ = 1) → IsUnit a := fun a k => ge_unit M w.ev hp fun W => (k W).ge
  obtain ⟨e₀, rfl⟩ := un e₀ fun W => (nm W).1
  have gl : ∀ a : M.A, (∀ W : c.Y, W.1 ∈ SheetPlacesOverDisc X t V ρ b → ‖M.e W a‖ = 1) → ∀ W, ‖M.e W (ε * a + (1 - ε))‖ = 1 := fun a k W => by
    by_cases m : W.1 ∈ SheetPlacesOverDisc X t V ρ b
    · simp [(h.2 W).1 m, k W m]
    · simp [(h.2 W).2 m]
  have nv : ∀ s : J.subgroupOf c.G, ∀ W, ‖M.e W (ε * (u s * s.1 • e₀.1 * e₀⁻¹.1) + (1 - ε))‖ = 1 := fun s => gl _ fun W _ => by
    rw [map_mul, map_mul, map_units_inv, norm_mul, norm_mul, norm_inv, (nm W).1, (nm W).2 s s.2, e_smul_eq_res_smul_e_inv_smul, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.norm_padicAbsGalois_smul, (nm _).1, inv_one, one_mul, one_mul]
  obtain ⟨g, a, n⟩ := ge_core w fx sg hp M hg h (oT o) st (fun s => (un _ (nv s)).unit) (fun s r => by
    have k : u (s.1 * r.1) = u s * s.1 • u r := by simpa [Matrix.vecMul, dotProduct] using congrFun (congrFun (cc.1 s r s.2 r.2) 0) 0
    have i : s.1 • e₀.1 * s.1 • e₀⁻¹.1 = 1 := by rw [← smul_mul', e₀.mul_inv, smul_one]
    simp only [IsUnit.unit_spec, Subgroup.coe_mul, k, Subgroup.smul_def (S := J.subgroupOf c.G), smul_add, smul_sub, smul_mul', smul_one, es s s.2, mul_smul]
    linear_combination (-(ε * u s * s.1 • u r * s.1 • r.1 • e₀.1 * e₀⁻¹.1)) * i + (u s * s.1 • e₀.1 * e₀⁻¹.1 + s.1 • u r * s.1 • r.1 • e₀.1 * s.1 • e₀⁻¹.1 - 1
      - u s * s.1 • e₀.1 * e₀⁻¹.1 * (s.1 • u r * s.1 • r.1 • e₀.1 * s.1 • e₀⁻¹.1)) * ee) (fun s k => Units.ext (by
    rw [IsUnit.unit_spec, ← mul_assoc, eq s ⟨s.2, Fx_le_Fx_of_subset sT k⟩, mul_assoc, e₀.mul_inv, mul_one, add_sub_cancel, Units.val_one])) nv
  refine ⟨(un _ (gl g n)).unit * e₀, fun W => by rw [Units.val_mul, map_mul, norm_mul, IsUnit.unit_spec, gl g n, (nm W).1, one_mul], fun s hs => ?_⟩
  have : (ε * (u s * s • e₀.1 * e₀⁻¹.1) + (1 - ε)) * s • g = g := a ⟨s, hs⟩
  simp only [Units.val_mul, IsUnit.unit_spec, smul_add, smul_sub, smul_mul', smul_one, es s hs]
  linear_combination (ε * e₀.1) * this - (ε * ε * u s * s • e₀.1 * s • g) * e₀.mul_inv + (e₀.1 * s • g - u s * s • e₀.1 - g * e₀.1 + e₀.1) * ee
end ProPGrothendieck.PadicSimpsonCocycles

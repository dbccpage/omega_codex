import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.UnramifiedParameter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TaylorPolynomial.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {X : ClosedCurveField p} {k : AnnulusChart X} (M : CompletedChartRing k) {f : X.Ω} (fR : f ∈ k.Rb) (f0 : f ≠ 0)
include hp
include fR f0 in
theorem dvd_mul_twistedInvariant_off_zeros {J : Subgroup X.Au} (o : IsOpenUnramifiedOnChart J k) (fx : ∀ s ∈ J, s f = f) (un : ∀ W : k.Y, X.ev W f = 0 → PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f)
    (ψ : X.Au → ℂ_[p]) (mu : ∀ s ∈ J, ∀ s' ∈ J, ψ (s * s') = ψ s * ψ s') (nr : ∀ s ∈ J, ‖ψ s - 1‖ ≤ (p : ℝ)⁻¹) {d d' : M.A} (dd : d * d' = 1) (nd : ‖d - 1‖ ≤ (p : ℝ)⁻¹)
    {T : Set X.Ω} (fT : T.Finite) (H : M.A) (hH : ∀ s : k.G, s.1 ∈ J → s • H = H) (hd : ∀ s : k.G, s.1 ∈ J ⊓ X.PointwiseFixingSubgroup T → M.j f ∣ H * (M.k (ψ s) * s • d - d))
    (β : M.A) (h : ∀ s : k.G, s.1 ∈ J → M.j f ∣ H * (M.k (ψ s) * s • β - β)) (z : ∀ W : k.Y, X.ev W f = 0 → M.e W H ≠ 0 → M.e W β = 0) : M.j f ∣ H * β := by
  classical
  have le : J ≤ k.G := o.1.trans inf_le_left
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have := finiteIndex_Fx_subgroupOf ev_holds₂ hp k.tr le fT
  have := Fintype.ofFinite (J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J)
  let i := Subgroup.inclusion le
  let I : Ideal M.A := Submodule.comap (LinearMap.mulLeft M.A H) (Ideal.span {M.j f})
  let m := Ideal.Quotient.mk I
  have me : ∀ a b, m a = m b ↔ M.j f ∣ H * (a - b) := fun a b => Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have sk : ∀ (s : J) c, i s • M.k c = M.k c := fun s c => smul_k_eq_of_mem_fx_Cs M (o.1 s.2).2 c
  let τ : J → M.A ⧸ I →+* M.A ⧸ I := fun s => Ideal.quotientMap I (MulSemiringAction.toRingHom k.G M.A (i s)) fun a ha => by
    obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 ha
    refine Ideal.mem_span_singleton.2 ⟨i s • b, ?_⟩
    have := congrArg (i s • ·) (show H * a = _ from e)
    simp only [smul_mul', hH (i s) s.2, smul_j_eq_j_apply M _ fR, show (i s).1 f = f from fx _ s.2] at this
    exact this
  have τm : ∀ s a, τ s (m a) = m (i s • a) := fun s a => rfl
  let E : {W : k.Y // X.ev W f = 0 ∧ M.e W H ≠ 0} → M.A ⧸ I →+* ℂ_[p] := fun W => Ideal.Quotient.lift I (M.e W.1) fun a ha => by
    obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 ha
    have := congrArg (M.e W.1) (show H * a = _ from e)
    rw [map_mul, map_mul, M.ej _ fR, W.2.1] at this
    simpa [W.2.2] using this
  have Em : ∀ W a, E W (m a) = M.e W.1 a := fun W a => rfl
  have ψ0 : ∀ s ∈ J, ψ s ≠ 0 := fun s h e => ((nr s h).trans_lt p1).ne (by simp [e])
  obtain ⟨F, hF⟩ : ∃ F : J → M.A ⧸ I, ∀ g, F g = m (M.k (ψ g) * i g • d) := ⟨_, fun _ => rfl⟩
  have F1 : ∀ s g : J, m (M.k (ψ s)) * τ s (F g) = F (s * g) := fun s g => by
    rw [hF, hF, τm, ← map_mul, smul_mul', sk, map_mul i, mul_smul, Subgroup.coe_mul, mu _ s.2 _ g.2, map_mul M.k, mul_assoc]
  have F2 : ∀ g n : J, n.1 ∈ X.PointwiseFixingSubgroup T → F (g * n) = F g := fun g n hn => by
    rw [← F1, (hF n).trans ((me _ _).2 (hd (i n) ⟨n.2, hn⟩)), τm, hF, map_mul]
  have F3 : ∀ W g, ‖E W (F g) - 1‖ ≤ (p : ℝ)⁻¹ := fun W g => by
    have a := (norm_e_le_norm M W.1 _).trans ((norm_G_smul_le M (i g) _).trans nd)
    rw [smul_sub, smul_one, map_sub, map_one] at a
    rw [hF, Em, map_mul, M.ek, show ∀ x y : ℂ_[p], x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) from fun x y => by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (nr _ g.2) a)))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((nr _ g.2).trans p1.le)).trans a
  obtain ⟨Z, fZ, hZ⟩ := exists_finite_orbits_cover_zeros ev_holds₂ hp o f0
  have fZ' : {W : {W : k.Y // X.ev W f = 0 ∧ M.e W H ≠ 0} | W.1.1 ∈ Z}.Finite := fZ.preimage (Subtype.val_injective.comp Subtype.val_injective).injOn
  rw [← sub_zero β, ← me, map_zero]
  refine twisted_invariant_eq_zero (ι := J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J) (QuotientGroup.mk 1) (fun s => MulAction.toPerm s) τ (m.comp M.k) E (fun s => m (M.k (ψ s))) (fun q => F q.out)
    (fun q => m (M.k (ψ q.out)⁻¹ * i q.out • d')) _ (fun s c => (τm _ _).trans (congrArg m (sk s c))) (fun W c => M.ek _ _) (fun q => ?_) (fun s q => ?_) (fun s => ?_)
    (fun W => z W.1 W.2.1 W.2.2) (fun a ha za => ?_) fZ'.toFinset (fun W => ?_) fun W q e => eq_of_pow_eq_of_norm_sub_one_le hp (F3 _ _) (F3 _ _) Fintype.card_ne_zero e
  · rw [hF, ← map_mul, mul_mul_mul_comm, ← smul_mul', dd, smul_one, ← map_mul, mul_inv_cancel₀ (ψ0 _ q.out.2)]; simp
  · obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul ((X.PointwiseFixingSubgroup T).subgroupOf J) (s * q.out)
    rw [F1, ← F2 _ n n.2, ← e, MulAction.toPerm_apply, ← smul_eq_mul, MulAction.Quotient.coe_smul_out]
  · rw [τm, ← map_mul, me]; exact h (i s) s.2
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_of_invariant_mod_of_vanishing_at_zeros hp M fR f0 o fx un (H * a) (fun s hs => by
      rw [smul_mul', hH s hs, ← mul_sub]; exact (me _ _).1 (ha ⟨s, hs⟩)) fun W e => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => za ⟨W, e, n⟩))))
  · obtain ⟨_, w, s, hs, rfl⟩ := hZ W.1 W.1.2 W.2.1
    have e : X.ev (s • W.1.1) f = 0 := (congrArg _ (fx s hs).symm).trans ((ev_smul_apply_of_fixes_c W.1.2.1 (mem_Fx_Cs_iff.1 (o.1 hs).2) (mem_valuationSubring_of_mem_Rb fR W.1)).trans W.2.1)
    refine ⟨⟨⟨_, smul_mem_Y_of_mem_G (le hs) W.1.2⟩, e, fun n => W.2.2 ((e_smul_eq_of_mem_fx_Cs M (s := i ⟨s, hs⟩) (o.1 hs).2 W.1 _ rfl H).symm.trans ((congrArg _ (hH (i ⟨s, hs⟩) hs)).trans n))⟩, fZ'.mem_toFinset.2 w, fun a ha => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    conv_rhs => rw [← ha ⟨s, hs⟩]
    exact (e_smul_eq_of_mem_fx_Cs M (s := i ⟨s, hs⟩) (o.1 hs).2 _ _ rfl a).symm
variable {t : X.Ω} {B : Set (Qb p)} {J J' : Subgroup X.Au} {V : X.ValuationRings} {ψ c c' : X.Au → ℂ_[p]}
theorem lower_bound_near_zero_of_order (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) {ρ : Qb p} {b x : X.Ω} (sh : IsSheetOverDisc X t B J V ρ b) (m : V ∈ X.PP t Bᶜ) (o : ∀ s ∈ J, s x = x) (gr : ∀ W ∈ X.PP t Bᶜ, x ∈ W)
    {e : ℕ} (v : V.valuation x = V.valuation (t - X.c (X.ev V t)) ^ e) : ∃ (r : Qb p) (c : ℝ), 0 < c ∧ ‖r‖ ≤ ‖ρ‖ ∧ IsSheetOverDisc X t B J V r b ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V r b, c * ‖X.ev W t - X.ev V t‖ ^ e ≤ ‖X.ev W x‖ := by
  have le := re_le rc ft
  set u := t - X.c (X.ev V t) with hu
  have u0 : u ^ e ≠ 0 := pow_ne_zero _ (sub_const_ne_zero_of_transcendental₂ rc.1 _)
  have uL : u ^ e ∈ fixedFieldOfSubgroup le := pow_mem (sub_mem (show t ∈ fixedFieldOfSubgroup le from fun s a => (mem_Fx_insert_Cs_iff.1 (le a)).1) ((fixedFieldOfSubgroup le).algebraMap_mem _)) e
  obtain ⟨q1, q2⟩ := (valuation_eq_one_iff_mem_and_ev_ne_zero m.1).1 (show V.valuation (x / u ^ e) = 1 by rw [map_div₀, v, ← map_pow, div_self ((map_ne_zero _).2 u0)])
  set g := X.ev V (x / u ^ e)
  have um : ∀ W ∈ X.PP t Bᶜ, u ∈ W := fun W w => sub_mem w.2.1 (c_mem_valuationSubring w.1 _)
  have hm : ∀ W ∈ X.PP t Bᶜ, x - X.c g * u ^ e ∈ W := fun W w => sub_mem (gr W w) (mul_mem (c_mem_valuationSubring w.1 _) (pow_mem (um W w) e))
  obtain ⟨K, hK⟩ := taylorPoly_bd hp rc ft sh hm
  have Z := ze_holds₂ p X hp t B J V ρ b _ K (e + 1) rc ft sh (sub_mem (show x ∈ fixedFieldOfSubgroup le from o) (mul_mem ((fixedFieldOfSubgroup le).algebraMap_mem g) uL)) hm hK (by
    rw [show x - algebraMap _ _ g * u ^ e = (x / u ^ e - X.c g) * u ^ e by rw [sub_mul, div_mul_cancel₀ _ u0]; rfl, map_mul, map_pow, pow_succ']
    exact mul_le_mul_left (valuation_le_parameter_of_unramified (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0) (lp_cg padicSimpson_w0) hp rc ft m (sub_mem (div_mem (show x ∈ fixedFieldOfSubgroup le from o) uL) ((fixedFieldOfSubgroup le).algebraMap_mem g)) (valuation_sub_placeValue_lt_one m.1 q1)) _)
  have ρ0 := norm_pos_iff.2 sh.1
  have g0 := norm_pos_iff.2 q2
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (r := min ‖ρ‖ (‖g‖ / 2 * ‖ρ‖ ^ (e + 1) / (|K| + 1))) (by positivity)
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at r1
  refine ⟨r, ‖g‖ / 2, by positivity, r1.1.le, (padicSimpson_areEdgeRepresentatives p X hp).2.2 t B J V ρ b sh V sh.2.1 r (norm_pos_iff.1 r0) r1.1.le, fun W w => ?_⟩
  have w' : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := ⟨PP_mono (Metric.closedBall_subset_closedBall r1.1.le) w.1, w.2⟩
  have w2 : W ∈ X.PP t Bᶜ := ⟨w.1.1, w.1.2.1, (sh.2.2.2.1 _ w'.1.2.2).1⟩
  have a := Z W w'
  have d := mem_closedBall_iff_norm.1 w.1.2.2
  erw [place_ev_sub w2.1 (gr W w2) (mul_mem (c_mem_valuationSubring w2.1 _) (pow_mem (um W w2) e)), place_ev_c_mul w2.1 _ (pow_mem (um W w2) e), place_ev_pow w2.1 (um W w2), place_ev_sub w2.1 w2.2.1 (c_mem_valuationSubring w2.1 _), placeValue_const w2.1] at a
  have n := norm_sub_norm_le (g * (X.ev W t - X.ev V t) ^ e) (X.ev W x)
  rw [norm_sub_rev, norm_mul, norm_pow] at n
  have : ‖X.ev W x - g * (X.ev W t - X.ev V t) ^ e‖ ≤ ‖g‖ / 2 * ‖X.ev W t - X.ev V t‖ ^ e := le_of_mul_le_mul_right (a.trans (by
    rw [pow_succ' _ e, ← mul_assoc, mul_right_comm (‖g‖ / 2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self K, abs_nonneg K, norm_nonneg (X.ev W t - X.ev V t)]) (by positivity))) (pow_pos ρ0 _)
  linarith
theorem order_cocycleForm_at_zero (hρ : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) (hρ' : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c' s; 0, 1]) (ft : J ≤ X.PointwiseFixingSubgroup {t}) (le : J' ≤ J) (rc : IsUnramifiedContinuousRep X t B J' (n := 0) 1)
    (nr : ∀ s ∈ J', ‖ψ s - 1‖ ≤ ((p : ℝ) ^ 12)⁻¹) {G h : X.Ω} {z : ℂ_[p]} (gi : ∀ s ∈ J, s G = G) (gr : ∀ W ∈ X.PP t Bᶜ, G ∈ W) (hi : ∀ s ∈ J, s h = h) (hr : ∀ W ∈ X.PP t Bᶜ, h ∈ W)
    (hG : ∀ V ∈ X.PP t Bᶜ, th X t (fun s => !![ψ s]) V 0 0 = z * X.ev V G) (m : V ∈ X.PP t Bᶜ) (hz : ∀ W ∈ X.PP t {X.ev V t}, X.ev W h ≠ 0 → ∃ s ∈ J, s • V = W)
    {e : ℕ} (e2 : e ≤ 2) (v : V.valuation G = V.valuation (t - X.c (X.ev V t)) ^ e) (z0 : e ≠ 0 → cr X t ψ c V = 0 ∧ cr X t ψ c' V = 0) :
    ∃ α α' : ℂ_[p], ¬ (α = 0 ∧ α' = 0) ∧ (e ≠ 2 → α = 1 ∧ α' = 0) ∧ ∃ ε > 0, ∃ K : ℝ, ∀ W ∈ X.PP t (Metric.ball (X.ev V t) ε),
      ‖X.ev W h‖ ^ e * ‖α * cr X t ψ c W + α' * cr X t ψ c' W‖ ≤ K * ‖X.ev W t - X.ev V t‖ ^ e := by
  have ht := hρ.1
  have hJ := re_le hρ ft
  obtain ⟨r, b, r0, -, -, sh, -⟩ := ((padicSimpson_areEdgeRepresentatives p X hp).2.1 t B J 2 _ hρ ft).1 V m
  obtain ⟨-, c1, c2⟩ := circle_charts_with_derivation_of_base padicSimpson_w0 p X hp t ht
  obtain ⟨a, ha⟩ : ∃ a, X.ev V t - a = r := ⟨_, sub_sub_cancel _ _⟩
  obtain ⟨k, g, ek⟩ := c1 a r r0
  obtain ⟨-, y0, y, -⟩ := c2 k _ _ g ek
  obtain ⟨M⟩ := mo_holds₂ p X hp k
  have ul : ∀ x y z : Qb p, ‖x - y‖ ≤ ‖r‖ → ‖y - z‖ ≤ ‖r‖ → ‖x - z‖ ≤ ‖r‖ := fun x y z a b => by
    rw [← sub_add_sub_cancel x y z]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  have yy : ∀ W ∈ k.Y, W ∈ X.PP t {w | ‖w - a‖ = ‖r‖} ∧ ‖X.ev W t - X.ev V t‖ ≤ ‖r‖ := fun W w => ⟨y ▸ w, ul _ a _ (y ▸ w :).2.2.le (by rw [norm_sub_rev, ha])⟩
  have hY : ∀ W ∈ k.Y, W ∈ X.PP t Bᶜ := fun W w => ⟨w.1, (yy W w).1.2.1, (sh _ (mem_closedBall_iff_norm.2 (yy W w).2)).1⟩
  have vY : V ∈ k.Y := y ▸ ⟨m.1, m.2.1, congrArg _ ha⟩
  have RB : ∀ x, (∀ s ∈ J, s x = x) → (∀ W ∈ k.Y, x ∈ W) → x ∈ k.Rb := fun x a b => mem_rb_of_forall_mem ev_holds₂ hp chart_maximumPrinciple_holds (fun W w s hs e => a s (hρ.2.2.2.2.2.2 W (hY W (Y0_subset_Y w)) s
    (mem_Fx_insert_Cs_iff.2 ⟨by rw [ek]; simp [(mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2], (mem_Fx_insert_Cs_iff.1 hs).2⟩) e).1) b
  have tf : ∀ x, ∀ s ∈ J, s (t - X.c x) = t - X.c x := fun x s hs => by rw [map_sub, (mem_Fx_insert_Cs_iff.1 (hJ hs)).1, (mem_Fx_insert_Cs_iff.1 (hJ hs)).2]
  have ta : ∀ x, ∀ W ∈ k.Y, t - X.c x ∈ W ∧ X.ev W (t - X.c x) = X.ev W t - x := fun x W w =>
    ⟨sub_mem (hY W w).2.1 (c_mem_valuationSubring w.1 x), by rw [place_ev_sub w.1 (hY W w).2.1 (c_mem_valuationSubring w.1 x), placeValue_const w.1]⟩
  set u := t - X.c (X.ev V t) with hu
  have u0 : u ≠ 0 := sub_const_ne_zero_of_transcendental₂ ht _
  have uR := RB u (tf _) fun W w => (ta _ W w).1
  have hR := RB h hi fun W w => hr W (hY W w)
  have un := fun {I : Subgroup X.Au} {n} {ρ : _ → Matrix (Fin n) (Fin n) _} (a : IsUnramifiedContinuousRep X t B I ρ) (b : I ≤ J) (W : k.Y) (o : X.ev W u = 0) {w} (f : ∀ s ∈ I, s w = w) l =>
    (valuation_le_parameter_of_unramified (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0) (lp_cg padicSimpson_w0) hp a (b.trans ft) (hY W W.2) f l).trans_eq (show _ = W.1.valuation u by rw [sub_eq_zero.1 ((ta _ W W.2).2.symm.trans o)])
  obtain ⟨f, hf⟩ : ∃ f, f = (t - X.c a) * G := ⟨_, rfl⟩
  have G0 : G ≠ 0 := fun o => pow_ne_zero e ((map_ne_zero _).2 u0) (by rw [← v, o, map_zero])
  have fR : f ∈ k.Rb := hf ▸ RB _ (fun s h => by rw [map_mul, tf a s h, gi s h]) fun W w => mul_mem (ta a W w).1 (gr W (hY W w))
  have ef : ∀ W ∈ k.Y, X.ev W f = (X.ev W t - a) * X.ev W G := fun W w => by rw [hf, place_ev_mul w.1 (ta a W w).1 (gr W (hY W w)), (ta a W w).2]
  have Q : ∀ i ≤ e, M.j u ^ i ∣ M.j h ^ i * M.j f := fun i ie => by
    have iv : ∀ s ∈ J, s (h ^ i * G / u ^ i) = h ^ i * G / u ^ i := fun s a => by rw [map_div₀, map_mul, map_pow, map_pow, hi s a, gi s a, tf _ s a]
    have mm : ∀ W ∈ k.Y, W.valuation h ^ i * W.valuation G ≤ W.valuation u ^ i → h ^ i * G / u ^ i ∈ W := fun W w o => by
      rw [← W.valuation_le_one_iff, map_div₀, map_mul, map_pow, map_pow]; exact div_le_one_of_le₀ o zero_le
    have h1 := fun (W : X.ValuationRings) w => (W.valuation_le_one_iff h).2 (hr W (hY W w))
    have g1 := fun (W : X.ValuationRings) w => (W.valuation_le_one_iff G).2 (gr W (hY W w))
    have qR := RB _ iv fun W w => by
      by_cases o : X.ev W u = 0
      · by_cases o' : X.ev W h = 0
        · exact mm W w ((mul_le_of_le_one_right' (g1 W w)).trans (pow_le_pow_left' (un hρ le_rfl ⟨W, w⟩ o hi ((ev_eq_zero_iff_valuation_lt_one w.1 (hr W (hY W w))).1 o')) i))
        obtain ⟨s, a, rfl⟩ := hz W ⟨w.1, (hY W w).2.1, sub_eq_zero.1 ((ta _ W w).2.symm.trans o)⟩ o'
        exact (mem_smul_and_ev_smul_eq_of_fixed (hJ a) m.1 (iv s a) (mm V vY ((mul_le_of_le_one_left' (pow_le_one' (h1 V vY) i)).trans (v ▸ pow_le_pow_right_of_le_one' (valuation_sub_placeValue_lt_one m.1 m.2.1).le ie)))).1
      · exact mm W w (by rw [(valuation_eq_one_iff_mem_and_ev_ne_zero w.1).2 ⟨(ta _ W w).1, o⟩, one_pow]; exact mul_le_one' (pow_le_one' (h1 W w) i) (g1 W w))
    have aR := RB _ (tf a) fun W w => (ta _ W w).1
    refine ⟨M.j (t - X.c a) * M.j (h ^ i * G / u ^ i), ?_⟩
    rw [← boundedUnramifiedMap_mul M aR qR, ← boundedUnramifiedMap_pow M uR, ← boundedUnramifiedMap_pow M hR, ← boundedUnramifiedMap_mul M ((boundedUnramifiedSubring k).pow_mem hR i) fR, ← boundedUnramifiedMap_mul M ((boundedUnramifiedSubring k).pow_mem uR i) ((boundedUnramifiedSubring k).mul_mem aR qR), hf]
    congr 1; field_simp
  have ch : ∀ c : X.Au → ℂ_[p], (IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) → ∃ β : M.A, (∀ W : k.Y, M.e W β = (X.ev W t - a : Qb p) * cr X t ψ c W) ∧
      ∀ s : k.G, s.1 ∈ J → M.k (ψ s) * s • β - β = M.j f * (M.k z * M.k (c s)) := fun c hρ => by
    obtain ⟨Θ, T1, T2, -⟩ := th_of_w0_re_he_hu_hf padicSimpson_w0 padicSimpson_areEdgeRepresentatives he_holds₂ hu_holds fieldNaturality_holds p X hp k M t B J 2 _ a hρ ft (y0 ▸ hY) ⟨r, .inl ek⟩
    have P : ∀ W : k.Y, Θ.map (M.e W) = !![z * (X.ev W f : ℂ_[p]), (X.ev W t - a : Qb p) * cr X t ψ c W; 0, 0] := fun W => by
      rw [T1 W (y0.ge W.2), ef W W.2, coe_Qb_mul, th_affine_eq fieldNaturality_holds hp (hY W W.2) hρ, hG W (hY W W.2)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_left_comm]
    obtain ⟨β, rfl⟩ : ∃ β, Θ = !![M.k z * M.j f, β; 0, 0] := by
      refine ⟨Θ 0 1, ?_⟩
      ext i j
      refine M.inj fun W => ?_
      have q := congrFun (congrFun (P W) i) j
      fin_cases i <;> fin_cases j <;> first | rfl | simpa [M.ej _ fR, M.ek] using q
    refine ⟨β, fun W => by simpa using congrFun (congrFun (P W) 0) 1, fun s h => ?_⟩
    have q := congrFun (congrFun (T2 s h) 0) 1
    simp [Matrix.mul_apply] at q
    rw [q]; ring
  obtain ⟨β, b1, b2⟩ := ch c hρ
  obtain ⟨β', b1', b2'⟩ := ch c' hρ'
  have r1 := norm_pos_iff.2 r0
  have fin : ∀ α α' : ℂ_[p], M.j u ^ e ∣ M.j h ^ e * (M.k α * β + M.k α' * β') → ∃ ε > 0, ∃ K : ℝ, ∀ W ∈ X.PP t (Metric.ball (X.ev V t) ε),
      ‖X.ev W h‖ ^ e * ‖α * cr X t ψ c W + α' * cr X t ψ c' W‖ ≤ K * ‖X.ev W t - X.ev V t‖ ^ e := fun α α' ⟨γ, q⟩ => ⟨_, r1, ‖γ‖ / ‖r‖, fun W w => by
    have n : ‖X.ev W t - a‖ = ‖r‖ := by
      have := mem_ball_iff_norm.1 w.2.2
      rw [← sub_add_sub_cancel _ (X.ev V t), ha, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le]
    have w' : W ∈ k.Y := y ▸ ⟨w.1, w.2.1, n⟩
    have := congrArg (fun x => ‖M.e ⟨W, w'⟩ x‖) q
    simp only [map_mul, map_pow, map_add, M.ek, M.ej _ hR, M.ej _ uR, b1, b1', mul_left_comm _ ((X.ev W t - a : Qb p) : ℂ_[p]), ← mul_add, norm_mul, norm_pow, PadicComplex.norm_extends, n] at this
    rw [div_mul_eq_mul_div, le_div_iff₀' r1, this, mul_comm, (ta _ W w').2]
    exact mul_le_mul_of_nonneg_right (norm_e_le_norm M _ _) (by positivity)⟩
  obtain rfl | e0 := eq_or_ne e 0
  · exact ⟨1, 0, by simp, by simp, fin _ _ (by simp)⟩
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have oj := (((padicSimpson_areEdgeRepresentatives p X hp).2.1 t B J 2 _ hρ ft).2 k M (y0 ▸ hY) ⟨a, r, .inl ek⟩).1
  have sj : ∀ {x}, x ∈ k.Rb → (∀ s ∈ J, s x = x) → ∀ s : k.G, s.1 ∈ J → s • M.j x = M.j x := fun a b s c => by rw [smul_j_eq_j_apply M s a, b _ c]
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := rc_character_of_affine (rc_of_le_subgroup hρ rc le)
  obtain ⟨d, d', T, dd, nd, fT, hd⟩ := exists_unit_dvd_twisted_smul_sub hp M (B := insert a B) ⟨h1, h2.insert a, h3, h4, h5, h6, fun W w => h7 W (PP_mono (Set.compl_subset_compl.2 (Set.subset_insert _ _)) w)⟩ (le.trans ft)
    ⟨.inl rfl, ⟨r, .inl ek⟩, fun W w x o => o.elim (· ▸ le_rfl) fun o => (yy W (Y0_subset_Y w)).1.2.2.trans_le (not_lt.1 fun l =>
      (sh _ (mem_closedBall_iff_norm.2 (ul _ _ _ (norm_sub_rev _ x ▸ l.le) (yy W (Y0_subset_Y w)).2))).1 o)⟩
    (fun W w => ⟨w.1, (hY W (Y0_subset_Y w)).2.1, fun o => o.elim (fun o => r1.ne (by simpa [o] using (yy W (Y0_subset_Y w)).1.2.2)) (hY W (Y0_subset_Y w)).2.2⟩) nr fR (hf ▸ mul_ne_zero (sub_const_ne_zero_of_transcendental₂ ht a) G0)
    (α := M.k z * M.j f) (fun W m => by rw [map_mul, M.ek, M.ej _ fR, hG W (hY W W.2), ef W W.2, coe_Qb_mul]; ring) (dvd_mul_left _ _)
  have Q1 : M.j u ∣ M.j h * M.j f := by simpa using Q 1 (by omega)
  have st : ∀ γ : M.A, (∀ s : k.G, s.1 ∈ J → M.j u ∣ M.j h * (M.k (ψ s) * s • γ - γ)) → M.e ⟨V, vY⟩ γ = 0 → M.j u ∣ M.j h * γ := fun γ a b =>
    dvd_mul_twistedInvariant_off_zeros hp M uR u0 (((padicSimpson_areEdgeRepresentatives p X hp).2.1 t B J' 0 _ rc (le.trans ft)).2 k M (y0 ▸ hY) ⟨_, r, .inl ek⟩).1 (fun s o => tf _ s (le o))
      (fun W o => ⟨fun s o => tf _ s (le o), (ev_eq_zero_iff_valuation_lt_one W.2.1 (ta _ W W.2).1).1 o, fun w => un rc le W o⟩) ψ (fun s h s' h' => (cocycle_of_rc_affine hρ (le h) (le h')).1)
      (fun s h => (nr s h).trans (inv_anti₀ (by positivity) (le_self_pow₀ p1.le (by omega)))) dd nd fT _ (fun s o => sj hR hi s (le o)) (fun s o => Q1.trans (mul_dvd_mul_left _ (hd s o))) γ
      (fun s o => a s (le o)) fun W o o' => by
        obtain ⟨s, i, e⟩ := hz W ⟨W.2.1, (hY W W.2).2.1, sub_eq_zero.1 ((ta _ W W.2).2.symm.trans o)⟩ fun n => o' (by simp [M.ej _ hR, n])
        obtain ⟨q, hq⟩ := a ⟨s, (oj.1 i).1⟩ i
        have := congrArg (M.e W) hq
        rw [map_mul, map_mul, map_sub, map_mul, e_smul_eq_of_mem_fx_Cs M (oj.1 i).2 ⟨V, vY⟩ W e.symm, b, M.ej _ uR, o] at this
        simpa [o'] using this
  obtain ⟨γ, g1⟩ := st β (fun s o => by rw [b2 s o, ← mul_assoc]; exact Q1.mul_right _) (by rw [b1, (z0 e0).1, mul_zero])
  obtain ⟨γ', g1'⟩ := st β' (fun s o => by rw [b2' s o, ← mul_assoc]; exact Q1.mul_right _) (by rw [b1', (z0 e0).2, mul_zero])
  obtain rfl | e1 := eq_or_ne e 1
  · exact ⟨1, 0, by simp, by simp, fin _ _ ⟨γ, by simpa using g1⟩⟩
  obtain rfl : e = 2 := by omega
  obtain ⟨α, α', n, o⟩ : ∃ α α' : ℂ_[p], ¬ (α = 0 ∧ α' = 0) ∧ α * M.e ⟨V, vY⟩ γ + α' * M.e ⟨V, vY⟩ γ' = 0 := by
    by_cases o : M.e ⟨V, vY⟩ γ = 0
    · exact ⟨1, 0, by simp, by simp [o]⟩
    · exact ⟨-M.e ⟨V, vY⟩ γ', _, fun n => o n.2, by ring⟩
  obtain ⟨q, hq⟩ := Q 2 le_rfl
  obtain ⟨δ, hδ⟩ := st (M.k α * γ + M.k α' * γ') (fun s o => ⟨q * (M.k α * (M.k z * M.k (c s)) + M.k α' * (M.k z * M.k (c' s))), mul_left_cancel_j_of_mem_rb ev_holds₂ (normOffFiniteFibres_of_hypothesis padicSimpson_w0) hp M uR u0 (by
    have a := congrArg (s • ·) g1
    have a' := congrArg (s • ·) g1'
    simp only [smul_mul', sj hR hi s o, sj uR (tf _) s o] at a a'
    rw [smul_add, smul_mul', smul_mul', smul_k_eq_of_mem_fx_Cs M (oj.1 o).2, smul_k_eq_of_mem_fx_Cs M (oj.1 o).2]
    linear_combination (M.k α * (M.k z * M.k (c s)) + M.k α' * (M.k z * M.k (c' s))) * hq + M.j h ^ 2 * (M.k α * b2 s o + M.k α' * b2' s o) +
      M.j h * (M.k α * (g1 - M.k (ψ s) * a) + M.k α' * (g1' - M.k (ψ s) * a')))⟩) (by simpa [M.ek] using o)
  exact ⟨α, α', n, by simp, fin _ _ ⟨δ, by linear_combination M.j u * hδ + M.j h * (M.k α * g1 + M.k α' * g1')⟩⟩
end ProPGrothendieck.HyperbolicCurves

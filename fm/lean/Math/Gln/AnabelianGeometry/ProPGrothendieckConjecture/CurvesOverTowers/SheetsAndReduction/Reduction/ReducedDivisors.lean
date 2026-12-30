import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Reduction.Functions

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {v : SheetVertexData X} {N : ℕ} {χ : X.Au → ZMod N} {r : Qb p → PrimeFieldAlgClosure p} {a b : Qb p} {W : X.ValuationRings} {s : X.Au} {w : X.Ω} {x : QuadraticArtinSchreierPoint p}
theorem s2_le {F : QuadraticArtinSchreierPoint p →₀ ℤ} (f : 0 ≤ F) {g : Rb p} (g0 : g ≠ 0) (e : mE F = Ideal.span {g}) (k : ℕ) : (k : ℤ) ≤ F x ↔ g ∈ a0_m x ^ k := by
  classical
  have n : (0 : QuadraticArtinSchreierPoint p →₀ ℤ) ≤ Finsupp.single x (k : ℤ) := Finsupp.single_nonneg.2 (Nat.cast_nonneg k)
  have s : mE (Finsupp.single x (k : ℤ)) = a0_m x ^ k := by rw [mE, Finsupp.prod_single_index (by simp)]; rfl
  refine ⟨fun l => ?_, fun m => ?_⟩
  · have := a1_add n (F := F - Finsupp.single x (k : ℤ)) fun y => by
      have := f y
      simp only [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply] at *
      split_ifs with q
      · subst q; omega
      · omega
    rw [add_sub_cancel, e, s] at this
    exact Ideal.mul_le_left (this.le (Ideal.mem_span_singleton_self g))
  · obtain ⟨G, g', q, -⟩ := exists_effective_class_eq_neg n g0 (s ▸ m)
    rw [a1_inj f (add_nonneg n g') (e.trans q.symm)]; simpa using g' x
theorem sub_algebraMap_mem_pow_one_not_mem_pow_two (x : QuadraticArtinSchreierPoint p) : a1_S - algebraMap (PrimeFieldAlgClosure p) (Rb p) x.1.1 ∈ a0_m x ^ 1 ∧ a1_S - algebraMap (PrimeFieldAlgClosure p) (Rb p) x.1.1 ∉ a0_m x ^ 2 := by
  have m (g : Rb p) := a1_c x g
  have a : a1_S - algebraMap (PrimeFieldAlgClosure p) (Rb p) x.1.1 ∈ a0_m x := by simpa [a1_S, a0_ev] using m a1_S
  have c : a1_Y - algebraMap (PrimeFieldAlgClosure p) (Rb p) x.1.2 ∈ a0_m x := by simpa [a1_Y, a0_ev] using m a1_Y
  refine ⟨(pow_one (a0_m x)).symm ▸ a, fun q => ?_⟩
  have := charP_of_injective_algebraMap (algebraMap (PrimeFieldAlgClosure p) (Rb p)).injective p
  have d : a1_Y - algebraMap (PrimeFieldAlgClosure p) (Rb p) x.1.2 ∈ a0_m x ^ 2 := by
    convert sub_mem (Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le (Ideal.pow_mem_pow c p)) (Ideal.mul_mem_right (a1_S + algebraMap (PrimeFieldAlgClosure p) (Rb p) x.1.1) _ q) using 1
    have := congrArg (algebraMap (PrimeFieldAlgClosure p) (Rb p)) x.2
    rw [map_sub, map_pow (algebraMap _ _), map_pow (algebraMap _ _)] at this
    rw [sub_pow_char]; linear_combination a1_r (p := p) + this
  have l : a0_m x ≤ a0_m x ^ 2 := Ideal.span_le.2 (by
    rintro _ (rfl | rfl)
    · rw [map_sub, map_sub]; exact q
    · rw [map_sub]; exact d)
  have := a1_can (Finsupp.single_nonneg.2 zero_le_one) (I := a0_m x) (J := ⊤) (by rw [a1_one, Ideal.mul_top, ← sq]; exact le_antisymm (Ideal.pow_le_self two_ne_zero) l)
  simpa using a0_ker x (this.ge (Submodule.mem_top (x := 1)))
variable {H : Subgroup X.Au} (h : VertexSubgroupData A U v χ r H)
include h
namespace VertexSubgroupData
theorem t0 {g} (m : (w, g) ∈ h.T) (g0 : g ≠ 0) : ∃ W ∈ v.P, ‖X.ev W w‖ = 1 := by
  obtain ⟨F, f, e⟩ := a1_fac (Ideal.span {g}) (by simpa)
  have : Infinite (QuadraticArtinSchreierPoint p) := .of_surjective (·.1.1) fun a => by
    obtain ⟨z, n, rfl⟩ := h.rd.2.2 a
    obtain ⟨W, k, rfl⟩ := exists_mem_sheet_ev_sub_div_eq h.sh n
    exact (h.yn k).2.2.imp fun x q => congrArg Prod.fst q.2
  obtain ⟨x, n⟩ := F.support.exists_notMem
  obtain ⟨W, k⟩ := h.su x
  obtain ⟨-, a, c⟩ := m.2 W x k
  refine ⟨W, k.1, a.eq_of_not_lt fun l => ?_⟩
  have := (s2_le f g0 e 1).2 ((pow_one (a0_m x)).symm ▸ (a1_ker x).ge (c.symm.trans ((h.rd.2.1 _ _ a a).2.2.2 l)))
  simp [Finsupp.notMem_support_iff.1 n] at this
def M (w : X.Ω) (F : QuadraticArtinSchreierPoint p →₀ ℤ) : Prop := ∃ c g, (X.c c * w, g) ∈ h.T ∧ g ≠ 0 ∧ 0 ≤ F ∧ mE F = Ideal.span {g}
theorem mo {g} (m : (w, g) ∈ h.T) (g0 : g ≠ 0) : ∃ F, h.M w F ∧ 0 ≤ F ∧ mE F = Ideal.span {g} := (a1_fac (Ideal.span {g}) (by simpa)).imp fun _ a => ⟨⟨1, g, by simpa, g0, a⟩, a⟩
theorem mm {w' F F'} (a : h.M w F) (b : h.M w' F') : h.M (w * w') (F + F') := by
  obtain ⟨c, g, m, g0, f, e⟩ := a
  obtain ⟨c', g', m', g1, f', e'⟩ := b
  exact ⟨c * c', g * g', by rw [map_mul, mul_mul_mul_comm]; exact mul_mem m m', mul_ne_zero g0 g1, add_nonneg f f', by rw [a1_add f f', e, e', Ideal.span_singleton_mul_span_singleton]⟩
theorem mu {F F'} (a : h.M w F) (b : h.M w F') : F = F' := by
  obtain ⟨c, g, m, g0, f, e⟩ := a
  obtain ⟨c', g', m', g1, f', e'⟩ := b
  wlog l : ‖c'‖ ≤ ‖c‖ generalizing c c' g g' F F'
  · exact (this c' g' m' g1 f' e' c g m g0 f e (not_le.1 l).le).symm
  have c0 : c ≠ 0 := fun z => (h.t0 m g0).elim fun W k => by simpa [z, place_ev_zero k.1.1.1] using k.2
  have := sub_mem m' (mul_mem (h.tc (a := c' / c) (by rw [norm_div]; exact div_le_one_of_le₀ l (norm_nonneg _))) m)
  rw [Prod.mk_mul_mk, Prod.mk_sub_mk, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ c0, sub_self] at this
  obtain rfl := sub_eq_zero.1 (by_contra fun n => (h.t0 this n).elim fun W k => by simpa [place_ev_zero k.1.1.1] using k.2)
  exact a1_inj f f' (by rw [e, e', Ideal.span_singleton_mul_left_unit ((Ne.isUnit fun z => g1 (by simp [z])).map _)])
theorem me (w0 : w ≠ 0) (j : ∀ s ∈ U.J, s w = w) (m : ∀ W ∈ v.P, w ∈ W) : ∃ F, h.M w F := by
  obtain ⟨z, z1, z2, -⟩ := exists_generic_point_on_circle_of_eventually Set.finite_empty (X.ev v.V v.t) h.sh.1 (((ev_holds₂ p X h.hp).2 _ h.vx.1).2.2 w w0)
  obtain ⟨W1, k1, rfl⟩ := (h.sh.2.2.2.1 z (mem_closedBall_iff_norm.2 z2.le)).2.1
  have n := ((valuation_eq_one_iff_mem_and_ev_ne_zero k1.1.1).1 (z1 W1 ⟨k1.1.1, k1.1.2.1, rfl⟩)).2
  have m' c W k := mul_mem (c_mem_valuationSubring (And.left (And.left k)) c) (m W k)
  obtain ⟨q, -, hq⟩ := sl_cut h.hp h.vx.1 h.lh h.sh (mul_ne_zero ((_root_.map_ne_zero _).2 (inv_ne_zero n)) w0) (m' _)
  obtain ⟨W0, k0, -, mx⟩ := exists_norm_eval_max_on_circle h.hp h.vx.1 h.sh.1 fun W k => (hq W k).2.1
  have e W (k : W ∈ v.P) : ‖X.ev W (q * (X.c (X.ev W1 w)⁻¹ * w))‖ = ‖X.ev W w‖ / ‖X.ev W1 w‖ := by
    rw [place_ev_mul k.1.1 (hq W k.1).1 (m' _ W k), norm_mul, s0_one ((hq W k.1).2.2.1 k), one_mul, place_ev_c_mul k.1.1 _ (m W k), inv_mul_eq_div, norm_div]
  have k : W0 ∈ v.P := by_contra fun u => by simpa [-map_inv₀, e W1 k1, n] using (mx W1 k1.1).trans_lt ((hq W0 k0).2.2.2 u)
  have l W (a : W ∈ v.P) : ‖X.ev W w‖ ≤ ‖X.ev W0 w‖ := (div_le_div_iff_of_pos_right (norm_pos_iff.2 n)).1 (e W a ▸ e W0 k ▸ mx W a.1)
  obtain ⟨g, t⟩ := h.tu (w := X.c (X.ev W0 w)⁻¹ * w) (fun s a => by rw [map_mul, j s a, (mem_Fx_insert_Cs_iff.1 (h.lh (h.uh a))).2]) fun W a => ⟨m' _ W a, by
    rw [place_ev_c_mul a.1.1 _ (m W a), inv_mul_eq_div, norm_div]; exact div_le_one_of_le₀ (l W a) (norm_nonneg _)⟩
  obtain ⟨x, y⟩ := (h.yn k).2.2
  have g0 : g ≠ 0 := fun z => by simpa [-map_inv₀, z, place_ev_c_mul k.1.1 _ (m W0 k), norm_pos_iff.1 ((norm_pos_iff.2 n).trans_le (l W1 k1)), h.rd.1] using (t.2 W0 x y).2.2
  exact (h.mo t g0).imp fun F a => ⟨_, g, t, g0, a.2⟩
theorem kl (j : ∀ s ∈ U.J, s w = w) (I : Ideal (Rb p)) (pr : I.IsPrime) (u : ∀ W x, v.R r W x → w ∉ W → a1_S - algebraMap _ _ x.1.1 ∉ I ∨ a1_Y - algebraMap _ _ x.1.2 ∉ I) : ∃ z ∈ h.T, z.2 ∉ I ∧ ∀ W ∈ v.P, z.1 * w ∈ W := by
  obtain ⟨F, s, f, c⟩ := exists_finite_orbit_representatives_places h.hp h.vx.1 (show Set.Finite _ from eventually_cofinite_mem_of_mem_PP h.vx.1 w) (A := {W ∈ v.P | w ∉ W}) (fun W k => ⟨k.1.1.1, k.1.1.2.1, fun q => k.2 (q W ⟨k.1.1.1, k.1.1.2.1, rfl⟩)⟩) w v.y
  have o W (k : W ∈ F) : ∃ z ∈ h.T, z.2 ∉ I ∧ z.1 * w ∈ W ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert v.t X.ConstantField₃), s v.y = v.y → s z.1 = z.1 := by
    obtain ⟨k, n⟩ := s k
    obtain ⟨a, b, x, y⟩ := h.yn k
    obtain ⟨z, m, i, l, fx⟩ : ∃ z ∈ h.T, z.2 ∉ I ∧ W.valuation z.1 < 1 ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert v.t X.ConstantField₃), s v.y = v.y → s z.1 = z.1 := (u W x y n).elim
      (fun i => ⟨_, sub_mem h.ts (h.tc a), by rwa [y.2] at i, (es k).2 ▸ valuation_sub_placeValue_lt_one k.1.1 (es k).1, fun s g _ => by simp only [Prod.fst_sub, map_mul, map_sub, mem_Fx_insert_Cs_iff.1 g]⟩)
      fun i => ⟨_, sub_mem h.ty (h.tc b), by rwa [y.2] at i, valuation_sub_placeValue_lt_one k.1.1 (h.vx.2.2.2.1 W k).2.1, fun s g e => by simp only [Prod.fst_sub, map_sub, e, mem_Fx_insert_Cs_iff.1 g]⟩
    obtain ⟨e, he⟩ := exists_valuation_eq_valuation_sub_zpow h.hp h.vx.1 (h.uh.trans h.lh) (l1_cs U).2 k.1 (h.un k) j fun z => n (z ▸ zero_mem _)
    refine ⟨_, pow_mem m (-e).toNat, mt (pr.mem_of_pow_mem _) i, ?_, fun s g e => by rw [Prod.pow_fst, map_pow, fx s g e]⟩
    have n0 : W.valuation (v.t - X.c (X.ev W v.t)) ≠ 0 := by simpa using sub_const_ne_zero_of_transcendental₂ h.vx.1 _
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, Prod.pow_fst, map_pow, he]
    refine (mul_le_mul_left (pow_le_pow_left₀ zero_le (valuation_le_valuation_sub_ev h.hp h.vx.1 (h.uh.trans h.lh) (l1_cs U).2 k.1 (h.un k) m.1 l) _) _).trans ?_
    rw [← zpow_natCast, ← zpow_add₀ n0]; exact zpow_le_one₀ (zero_lt_iff.2 n0) (valuation_sub_placeValue_lt_one k.1.1 k.1.2.1).le (by omega)
  classical
  choose! z z1 z2 z3 z4 using o
  have m W (k : W ∈ v.P) {z} (m : z ∈ h.T) : z.1 ∈ W := (h.yn k).2.2.elim fun x y => (m.2 W x y).1
  refine ⟨∏ W ∈ f.toFinset, z W, prod_mem fun W k => z1 W (f.mem_toFinset.1 k), fun i => ?_, fun W k => by_contra fun n => ?_⟩
  · rw [Prod.snd_prod] at i
    obtain ⟨W, k, i⟩ := (Ideal.IsPrime.prod_mem_iff (hp := pr)).1 i; exact z2 W (f.mem_toFinset.1 k) i
  · obtain ⟨Y, y, g, a, rfl, d, e⟩ := c W ⟨k, fun q => n (mul_mem (m W k (prod_mem fun W k => z1 W (f.mem_toFinset.1 k))) q)⟩
    rw [← Finset.prod_erase_mul _ _ (f.mem_toFinset.2 y), Prod.fst_mul, mul_assoc] at n
    exact n (mul_mem (m _ k (prod_mem fun W k => z1 W (f.mem_toFinset.1 (Finset.mem_of_mem_erase k)))) (by rw [← z4 Y y g a e, ← d, ← map_mul]; exact apply_mem_smul_valuationSubring_iff.2 (z3 Y y)))
def G : Subgroup (X.Ωˣ × Multiplicative (QuadraticArtinSchreierPoint p →₀ ℤ)) where
  carrier := {z | ∃ b F, h.M b F ∧ h.M (z.1 * b) (z.2.toAdd + F)}
  one_mem' := (h.mo (w := 1) (one_mem _) one_ne_zero).elim fun F a => ⟨1, F, a.1, by simpa using a.1⟩
  mul_mem' := fun ⟨b, F, a, c⟩ ⟨b', F', a', c'⟩ => ⟨_, _, h.mm a a', by simpa [mul_mul_mul_comm _ _ b, add_add_add_comm _ _ F] using h.mm c c'⟩
  inv_mem' := fun ⟨b, F, a, c⟩ => ⟨_, _, c, by simpa using a⟩
theorem gx {z} (m : z ∈ h.G) (j : ∀ s ∈ U.J, s z.1.1 = z.1.1) (u : ∀ W, v.R r W x → z.1.1 ∈ W) : 0 ≤ z.2.toAdd x := by
  obtain ⟨y, t, i, k⟩ := h.kl j _ (RingHom.ker_isPrime (a0_ev x)) fun W x' q n => by
    by_contra! e
    have c a : a0_ev x (algebraMap _ _ a) = a := (AdjoinRoot.lift_of _).trans (eval_C ..)
    simp only [RingHom.mem_ker, map_sub, c, sub_eq_zero] at e
    obtain rfl : x = x' := Subtype.ext (Prod.ext (by simpa [a0_ev, a1_S] using e.1) (by simpa [a0_ev, a1_Y] using e.2))
    exact n (u W q)
  have y0 : y.2 ≠ 0 := fun e => i (e ▸ zero_mem _)
  obtain ⟨F, a, f, e⟩ := h.mo t y0
  obtain ⟨G, c⟩ := h.me (mul_ne_zero (fun e => (h.t0 t y0).elim fun W k => by simpa [e, place_ev_zero k.1.1.1] using k.2) z.1.ne_zero) (fun s a => by rw [map_mul, t.1 s a, j s a]) k
  obtain ⟨b, E, d, d'⟩ := m
  have := DFunLike.congr_fun (h.mu (h.mm c d) (mul_assoc _ _ b ▸ h.mm a d')) x
  have := mt (s2_le (x := x) f y0 e 1).1 fun q => i (a0_ker x (pow_one (a0_m x) ▸ q))
  obtain ⟨_, _, -, -, g, -⟩ := c
  have := g x
  simp only [Finsupp.add_apply, Finsupp.zero_apply] at *
  omega
theorem pr (w0 : w ≠ 0) (j : ∀ s ∈ U.J, s w = w) {E} (d : IsDivisorReduction₃ U v r w E) : E ∈ PrincipalDivisors₃ p := by
  classical
  obtain ⟨y, t, i, k⟩ := h.kl j ⊥ Ideal.isPrime_bot fun W x _ _ => .inl fun e => (sub_algebraMap_mem_pow_one_not_mem_pow_two x).2 (bot_le (a := a0_m x ^ 2) e)
  obtain ⟨F, a, -⟩ := h.mo t i
  obtain ⟨G, c⟩ := h.me (mul_ne_zero (fun e => (h.t0 t i).elim fun W k => by simpa [e, place_ev_zero k.1.1.1] using k.2) w0) (fun s a => by rw [map_mul, t.1 s a, j s a]) k
  have P {w F} (a : h.M w F) : F ∈ PrincipalDivisors₃ p := by obtain ⟨_, g, -, -, f, e⟩ := a; exact AddSubgroup.subset_closure ⟨f, g, e⟩
  convert sub_mem (P c) (P a)
  have m : (Units.mk0 w w0, .ofAdd (G - F)) ∈ h.G := ⟨_, F, a, by simpa [mul_comm] using c⟩
  obtain ⟨n, W, e, x, rfl, hW, cv⟩ := d
  have o i : ∃ F : QuadraticArtinSchreierPoint p →₀ ℤ, (Units.mk0 _ (sub_const_ne_zero_of_transcendental₂ h.vx.1 (X.ev (W i) v.t)), .ofAdd F) ∈ h.G ∧ F (x i) = 1 := by
    have u := sub_algebraMap_mem_pow_one_not_mem_pow_two (x i)
    have n0 := ne_of_mem_of_not_mem (zero_mem _) u.2 |>.symm
    have t := sub_mem h.ts (h.tc (h.yn (hW i).1).1)
    rw [Prod.mk_sub_mk, ← show (x i).1.1 = r _ from congrArg Prod.fst (hW i).2.1, SheetVertexData.S, ← inv_mul_eq_div, map_mul, ← mul_sub, map_sub, sub_sub_sub_cancel_right] at t
    obtain ⟨F, -, f, e⟩ := h.mo t n0
    obtain ⟨b, E, c, -⟩ := h.G.one_mem
    have := (s2_le f n0 e 1).2 u.1
    have := mt (s2_le f n0 e 2).1 u.2
    exact ⟨F, ⟨b, E, c, h.mm ⟨_, _, t, n0, f, e⟩ c⟩, by omega⟩
  choose D hD D1 using o
  ext z
  have q := div_mem m (prod_mem (t := Finset.univ.filter (x · = z)) fun i _ => zpow_mem (hD i) (e i))
  set Z := (_ / _ : X.Ωˣ × Multiplicative (QuadraticArtinSchreierPoint p →₀ ℤ)) with hZ
  have e1 : Z.1.1 = w / ∏ i ∈ Finset.univ.filter (x · = z), (v.t - X.c (X.ev (W i) v.t)) ^ e i := by simp [hZ, Prod.fst_prod]
  have zj s (a : s ∈ U.J) : s Z.1.1 = Z.1.1 := by simp only [e1, map_div₀, map_prod, map_zpow₀, map_sub, j s a, mem_Fx_insert_Cs_iff.1 (h.lh (h.uh a))]
  have sm {Y i} (y : v.R r Y z) (a : x i = z) (n : ¬ ∃ s ∈ U.J, s • W i = Y) : Y.valuation ((v.t - X.c (X.ev (W i) v.t)) ^ e i) = 1 := by
    rw [map_zpow₀, (valuation_eq_one_iff_mem_and_ev_ne_zero y.1.1.1).2 ⟨sub_mem y.1.1.2.1 (c_mem_valuationSubring y.1.1.1 _), fun q => ?_⟩, one_zpow]
    rw [place_ev_sub y.1.1.1 y.1.1.2.1 (c_mem_valuationSubring y.1.1.1 _), placeValue_const y.1.1.1, sub_eq_zero] at q
    obtain ⟨s, g, rfl⟩ := exists_smul_eq_of_ev_eq h.vx.1 h.sh (hW i).1 y.1 q.symm
    obtain ⟨c, c0, l⟩ := h.tr g fun u => n ⟨s, u, rfl⟩
    exact c0 (left_eq_add.1 ((congrArg Prod.snd ((hW i).2.1.symm.trans (a ▸ y.2))).trans (l _ (hW i).1)))
  have u Y (y : v.R r Y z) : Y.valuation Z.1.1 = 1 := by
    by_cases n : ∃ i, ∃ s ∈ U.J, s • W i = Y
    · obtain ⟨i, s, g, rfl⟩ := n
      obtain rfl : x i = z := Subtype.ext (by
        rw [y.2, (hW i).2.1, SheetVertexData.S, SheetVertexData.S, (h.mv (h.uh g) (hW i).1).2, ← ev_smul_apply_of_fixes_c (hW i).1.1.1 (mem_Fx_insert_Cs_iff.1 (h.lh (h.uh g))).2 (h.vx.2.2.2.1 _ (hW i).1).2.1, h.yj g])
      rw [← zj s g, valuation_smul_eq_one_iff, e1, map_div₀, map_prod, Finset.prod_eq_single_of_mem i (by simp) fun i' a ne => sm ⟨(hW i).1, (hW i).2.1⟩ (by simpa using a) fun ⟨s, g, q⟩ => ne ((hW i').2.2.2 i s g q), map_zpow₀, ← (hW i).2.2.1, div_self (by simpa)]
    · rw [e1, map_div₀, map_prod, (cv Y y.1).resolve_right n, Finset.prod_eq_one fun i a => sm y (by simpa using a) fun q => n ⟨i, q⟩, div_one]
  have := le_antisymm (neg_nonneg.1 (h.gx (inv_mem q) (fun s a => by simp [zj s a]) fun Y y => by simp [← ValuationSubring.valuation_le_one_iff, u Y y])) (h.gx q zj fun Y y => (Y.valuation_le_one_iff _).1 (u Y y).le)
  simp only [hZ, Prod.snd_div, Prod.snd_prod, Prod.pow_snd, toAdd_div, toAdd_prod, toAdd_zpow, toAdd_ofAdd, Finsupp.sub_apply (G - F), Finsupp.finsetSum_apply, sub_eq_zero] at this
  rw [this, Finsupp.finsetSum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]; split_ifs with q <;> [simp [← q, D1]; rfl]
end VertexSubgroupData
omit h
theorem s2_holds : S2 := fun _ _ _ hp _ _ _ _ _ _ _ _ _ _ _ hm le ke _ _ vx _ i rd => (s2_mk hp hm le ke (vx i).1 rd).elim fun _ h => ⟨fun _ _ w0 j => h.pr w0 j, h.su⟩
end ProPGrothendieck.CurvesOverTowers

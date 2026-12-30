import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.SmallCells
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.SubspaceHeights
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.SmallNumbers
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.RemoteTestProfile
import Gln.GaussianModel.FiniteCovers.CostFunction.FlagApproximation

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Cost
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Target P) {N : Z → L.Sub Unit} {ℓ δ ξ ε η s e l H : ℝ}

@[simps] abbrev source (s : ℝ) (m : ℓ ∈ Icc (1 / 2) (2 / 3)) : P.Band :=
  have e := T.mass_stripOn (h := 1) (ξ := s) (ℓ := ℓ) (by linarith [m.1])
  ⟨T.w, stripOn T.H 1 s ℓ, isOpenProfile_stripOn _ zero_le_one, by linarith [m.1], by linarith [m.2, (Nat.ofNat_le_cast (α := ℝ)).2 T.le_w]⟩

theorem mass_source (s) (m : ℓ ∈ Icc (1 / 2) (2 / 3)) : mass (source T s m).ψ = ℓ / 2 := (T.mass_stripOn (by linarith [m.1])).trans (by simp)

abbrev marking (B : P.Band) (n : Stepwise N) (c : ∀ z, P.ConstW (N z)) : Marking P :=
  ⟨B.ψ, N, B.profile, n, fun z => P.rat_of_const (c z).1, fun z => (c z).2⟩

theorem light_of_const {X} (c : P.ConstW X) : P.IsSubspaceOfW X ∧ Bdl X ∧ ht X ≤ 0 := ⟨c.2, (P.neutral_of_const c.1).1, (P.neutral_of_const c.1).2.le⟩

theorem exists_far [Linear Z] : ∃ C ≥ 1, ∀ ⦃δ m b s ℓ N⦄ (mem : ℓ ∈ Icc (1 / 2) (2 / 3)) (f : Fine b m N) (c : ∀ z, P.ConstW (N z)), 0 < δ → s ≤ 0 →
    1 - s ≤ b → 1 ≤ m → C * (δ * m) ≤ 1 → ht ((marking (source T s mem) f.1 c).poly T.w) ≤ δ⁻¹ ∧
      ∀ ξ ≥ C * (1 + log δ⁻¹), ∀ ε ∈ Icc (C * δ) (1 / 2), ∃ X : (source T s mem).Crossing, T.Far X (marking (source T s mem) f.1 c) δ ξ ε := by
  obtain ⟨A, probes⟩ := T.exists_isTestProfileCrossing
  obtain ⟨C₁, p₁, energy⟩ := exists_energy_strip T
  obtain ⟨p, good⟩ := P.eventually_good.exists
  obtain ⟨C, c₀, c₁, c₂, c₃⟩ := ((eventually_ge_atTop (5 : ℝ)).and ((eventually_ge_atTop A).and ((eventually_ge_atTop (1 + C₁)).and
    (eventually_ge_atTop (log p + 12 * T.w))))).exists
  have w := (Nat.ofNat_le_cast (α := ℝ)).2 T.le_w
  refine ⟨C, by linarith, fun δ m b s ℓ N mem f c pδ ns hb hm small => ?_⟩
  have ⟨l₁, l₂⟩ := mem
  have d : δ ≤ 1 / 5 := by nlinarith [le_mul_of_one_le_right pδ.le hm]
  have lg : 0 ≤ log δ⁻¹ := log_nonneg (one_le_inv_iff₀.2 ⟨pδ, by linarith⟩)
  have es := exp_le_one_iff.2 ns
  obtain ⟨bdl, le⟩ := (energy (ξ := s) (ℓ := ℓ) f one_pos (by grind) (by grind) hm ((log_le_sub_one_of_pos (by positivity)).trans (by
    linarith [inv_anti₀ (by norm_num) l₁]))).ht_le (N := id) (lo := 0) (t := 3) (fun z => light_of_const (c z)) (source T s mem).profile (source T s mem).lt
      (by norm_num) (fun _ n => (exp_le_of_strip (by grind) n).trans (by nlinarith)) fun _ _ => rk_nonneg _
  have le : ht ((marking (source T s mem) f.1 c).poly T.w) ≤ δ⁻¹ := le.trans (by
    have : C * m ≤ δ⁻¹ := by rw [← one_div, le_div_iff₀ pδ]; linarith
    rw [mass_source T s mem]
    nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ C₁ * m * 1) (by nlinarith : exp s * (1 * ℓ / 2) ≤ 1)])
  refine ⟨le, fun ξ far ε hε => ?_⟩
  have int (a b : ℝ) : Integrable ((Ioo a b).indicator fun _ => (1 : ℝ)) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  obtain ⟨X, h⟩ := probes δ ⟨pδ, by linarith⟩ ξ (by nlinarith) (source T s mem) _ ((Ioo (s + δ) (s + ℓ - δ)).indicator fun _ => 1) s ns (stripOn_eq _)
    (by rw [mass_source T s mem]; dsimp; linarith) (fun t => by simp only [indicator]; grind)
    (fun t => by have := log_two_gt_d9; simp only [indicator]; grind) (fun t t' => by simp only [indicator]; grind) ((int _ _).sub (int _ _))
  have h : T.Probes X δ ξ ε := h.mono (by
    rw [integral_sub' (int _ _) (int _ _), integral_indicator_const _ measurableSet_Ioo, integral_indicator_const _ measurableSet_Ioo,
      Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Ioo_of_le (by linarith)]
    simp only [smul_eq_mul]; nlinarith [hε.1])
  refine ⟨X, h, rfl, by rw [mass_source T s mem]; linarith, pδ, ⟨p, good, fun i => ?_, le_trans (by gcongr) hε.1⟩, hε.2, bdl, le.trans ?_⟩
  · have := (stripOn_ne_zero.1 (h.ne_zero i pδ.le)).1.2.2
    rw [Z.pos_real] at this; nlinarith
  · rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_exp]
    push_cast; nlinarith [log_inv δ]

variable {T} in
theorem abs_law_sub {B : P.Band} {X : B.Crossing} {M : Marking P} (h : T.Far X M δ ξ ε) {Y : L.Sub Unit} (y : Bdl Y) (le : X.K ≤ Y) (k : ε ≤ η) (z : 0 ≤ η)
    (price : ht Y ≤ comass X.β * (1 - sh X.K Y + η)) (near : X.mean (X.beyond · (M.poly B.w) Y) ≤ η)
    (r : ∀ z, M.ψ z ≠ 0 → sh X.K Y - η ≤ rk (M.N z)) (p : 0 < l) (half : 2 * l ≤ mass B.ψ) :
    |M.law.real (Ici (-l)) - sh X.K Y| * l ≤ 2 * ((2 * B.w + 4) * η) := by
  have e (t) : sh X.K (M.V B.w t) = M.law.real (Ici t) := by
    have := h.free.hasShare t isOpen_univ
    rw [indicator_univ] at this
    rw [sh, this, mul_div_cancel_right₀ _ X.corank_K_pos.ne']
  refine abs_sub_le_of_integrals (r := fun t => M.law.real (Ici t)) (u := fun t => sh X.K (M.V B.w t ⊔ Y)) (fun _ _ l => measureReal_mono (Ici_subset_Ici.2 l))
    (fun _ _ l => sh_mono (sup_le_sup_right ((M.V _).antitone l) _)) (fun t => (e t).ge.trans (sh_mono le_sup_left)) (fun _ => sh_mono le_sup_right)
    ((h.integral_sh_le y le z price).trans ?_) ?_ p half
  · nlinarith [X.mean_nonneg fun _ m => X.beyond_nonneg (M.poly B.w) Y m, h.mass_le, h.small]
  · have := le_meanOver M.profile (h.ψ_eq ▸ B.pos) (M.stepwise.comp (rk · - 1)) (c := sh X.K Y - η - 1) (.of_forall fun z n => by linarith [r z n])
    rw [meanOver, le_div_iff₀ (h.ψ_eq ▸ B.pos)] at this
    rw [← h.ψ_eq, integral_tails M.ae_law, M.integral_law, Marking.mean]
    nlinarith [h.ψ_eq ▸ h.mass_le]

variable (P) in
structure Spread (w : ℕ) (φ : Z → ℝ) (N : Z → L.Sub Unit) (p : Nat.Primes) (l s e H : ℝ) (X : L.Sub Unit) : Prop where
  rat : P.Rat X
  bdl : Bdl X
  ht_le : ht X ≤ H
  le_mult : X ≤ P.mult w p (w - l)
  le : X ≤ cellwise (P.K w) φ N
  share {α β} : IsOpenProfile α → IsOpenProfile β → α ≤ β → (∀ z, φ z ≠ 0 → β z = 0) → 2 * mass β ≤ l →
    |w * (rk (X ⊓ P.K w α) - rk (X ⊓ P.K w β)) - s * (mass β - mass α)| ≤ e * (mass β - mass α)

theorem rat_poly (B : P.Band) (n : Stepwise N) (c : ∀ z, P.ConstW (N z)) (u : Z) : P.Rat (cellwise (P.K B.w) B.ψ N) ∧
    P.c.tr u (cellwise (P.K B.w) B.ψ N) = cellwise (P.K B.w) (Z.shift u B.ψ) fun z => N (z * u⁻¹) :=
  tr_cellwise P (N' := fun z => N (z * u⁻¹)) B.profile B.lt u n (fun z => P.rat_of_const (c z).1) (fun z => (c z).2) (fun _ => (c _).2) fun z => by
    simpa using P.c.tr_const (u := u) (c z).1

theorem exists_spread_of_law (B : P.Band) (n : Stepwise N) (c : ∀ z, P.ConstW (N z)) (p) (w : mass B.ψ + l < B.w) (b : Bdl ((marking B n c).poly B.w))
    (h : ∀ t ∈ Icc (l / 2) l, |(marking B n c).law.real (Ici (-t)) - s| ≤ e) (u : Z) :
    ∃ X, Spread P B.w (Z.shift u B.ψ) (fun z => N (z * u⁻¹)) p l s e (Z.exp u * ht ((marking B n c).poly B.w)) X := by
  set M := marking B n c
  have z : 0 ≤ B.w - l := by linarith [B.pos]
  have eq : M.multiples B.w (.single p (B.w - l)) = cellwise (P.K B.w) B.ψ N ⊓ P.mult B.w p (B.w - l) := by
    rw [Marking.multiples, Finsupp.sum_single_index (by simp), Plane.mult, Plane.prime, max_eq_left z]; rfl
  obtain ⟨r, tr⟩ := rat_poly B n c u
  have cm := P.const_mult B.w p (B.w - l)
  have nm := P.neutral_of_const cm
  have rat := P.Rat.inf r (P.rat_of_const cm)
  obtain ⟨bdl, hgt⟩ := P.c.bundle_translate_and_height rat (Bdl.inf b nm.1) u
  refine ⟨_, P.c.alg_tr u rat, bdl, hgt.trans_le (mul_le_mul_of_nonneg_left ((ht_inf_le b nm.1).trans (by simp [nm.2])) (Z.exp_pos u).le),
    ((P.c.tr u).mono rat (P.rat_of_const cm) inf_le_right).trans (P.c.tr_const cm).le, ((P.c.tr u).mono rat r inf_le_left).trans tr.le,
    fun {α β} oα oβ le free small => ?_⟩
  have key {α} (o : IsOpenProfile α) (le : α ≤ β) :
      B.w * rk (P.c.tr u (cellwise (P.K B.w) B.ψ N ⊓ P.mult B.w p (B.w - l)) ⊓ P.K B.w α) = ∫ x, max (l - mass α + x) 0 ∂M.law := by
    have := M.rk_multiples (w := B.w) (β := Z.shift u⁻¹ α) ⟨o.shift _, fun {z} m => ((le _).trans (free _ (by simpa [Flow.shift] using m.1)).le).antisymm (o.1 _), by
      rw [mass_shift]; dsimp [M]; linarith [mass_mono o.profile oβ.profile le, mass_nonneg o.profile]⟩ (s := .single p (B.w - l)) (Finsupp.single_nonneg.2 z)
    rw [eq, ← P.c.rk_tr u, (P.c.tr u).map_inf rat (P.rat_K _ _), P.tr_K _ (o.shift _).profile,
      show Z.shift u (Z.shift u⁻¹ α) = α by ext; simp [Flow.shift]] at this
    exact this.trans (by rw [Finsupp.sum_single_index rfl]; simp)
  have m₀ := mass_nonneg oα.profile
  have m := mass_mono oα.profile oβ.profile le
  obtain ⟨lo, hi⟩ := integral_max_sub M.ae_law (sub_le_sub_left m l)
  rw [mul_sub, key oα le, key oβ le_rfl, abs_le]
  constructor
  · nlinarith [(abs_le.1 (h (l - mass β) ⟨by linarith, by linarith⟩)).1]
  · nlinarith [(abs_le.1 (h (l - mass α) ⟨by linarith, by linarith⟩)).2]

theorem shift_stripOn (h ξ ℓ c : ℝ) : Z.shift (Z.real (-c)) (stripOn T.H h ξ ℓ) = stripOn T.H h (ξ - c) ℓ := by
  ext z; rw [Flow.shift, stripOn_apply, stripOn_apply]; congr 1
  rw [mul_mem_cancel_right (inv_mem (T.real_mem _)), Z.pos_mul, Z.pos_inv, Z.pos_real]; grind

theorem two_thirds : (2 / 3 : ℝ) ∈ Icc (1 / 2) (2 / 3) := by norm_num

theorem eventually_spread [Linear Z] : ∀ᶠ K in atTop, ∀ ⦃e δ m b Box N⦄, Small K e δ m → Standard T Box N b m e → ∀ (p) ⦃c : ℝ⦄, |c| ≤ 4 * b →
    ∃ X, Spread P T.w (source T (-1 / 3 - c) two_thirds).ψ N p (e ^ 3) (rk (Box 1)) e (exp (-c) * δ⁻¹) X := by
  obtain ⟨C, one, far⟩ := exists_far T
  obtain ⟨C₁, p₁, energy⟩ := exists_energy_strip T
  filter_upwards [eventually_ge_atTop (2 * C), eventually_ge_atTop C₁, eventually_ge_atTop (32 * (2 * T.w + 4) : ℝ)] with K k₁ k₂ k₃ e δ m b Box N sm h p c hc
  have w := (Nat.ofNat_le_cast (α := ℝ)).2 T.le_w
  have pe := sm.e_pos
  have pδ := sm.pos
  have hm := sm.one_le_m
  have big := sm.le_inv
  have hb := h.le.1
  have p5 := pow_pos pe 5
  have e3 := sm.pow_le (C := 6) (i := 0) (j := 3) (by linarith)
  have f : Fine b m fun z => N (z * Z.real (-c)) := (h.fine.mul_right _).mono (by rw [Z.pos_real, abs_neg]; linarith) le_rfl
  have cw (z) := h.constW (z * Z.real (-c))
  have zone {z} (a : z ∈ T.H) (l : |Z.pos z| ≤ b) : z * Z.real (-c) ∈ T.zone (5 * b) :=
    ⟨mul_mem a (T.real_mem _), by rw [Z.pos_mul, Z.pos_real]; grind⟩
  have high {z} (n : stripOn T.H δ (e⁻¹ / 2) δ z ≠ 0) := zone (stripOn_ne_zero.1 n).1.1 (by
    have ⟨a, b⟩ := (stripOn_ne_zero.1 n).1.2; rw [abs_le]; constructor <;> linarith [sm.mem.2])
  obtain ⟨hgt, ex⟩ := far (s := -1 / 3) two_thirds f cw pδ (by norm_num) (by linarith) hm (by simpa using sm.mul_m_le (C := C) (i := 0) (by linarith))
  obtain ⟨X, x⟩ := ex (e⁻¹ / 2) (by linarith [sm.mul_log_le k₁]) (e ^ 5)
    ⟨sm.δ_le (by linarith), by linarith [sm.pow_le (C := 2) (i := 0) (j := 5) (by linarith)]⟩
  obtain ⟨bdl, mem, price⟩ := (energy (ξ := e⁻¹ / 2) f pδ sm.mem (by rw [abs_of_pos (by positivity)]; linarith) hm sm.log_le_m).price T (N := id) (H := 0)
    (w := T.w) (lo := max 0 (rk (Box 1) - e ^ 5)) (hi := rk (Box 1) + e ^ 5) (fun z => by simpa using light_of_const (cw z)) sm.mem
    (by have := T.le_w; omega) (by positivity) (le_max_left ..) fun z n => by
      have := abs_le.1 (h.abs_rk (high n)); exact ⟨max_le (rk_nonneg _) (by dsimp; linarith), by dsimp; linarith⟩
  have lo := le_max_right 0 (rk (Box 1) - e ^ 5)
  simp only [← x.β_eq, id] at bdl mem price
  have law {l} := abs_law_sub (l := l) (η := 4 * e ^ 5) x bdl (le_cellwise ..) (by linarith) (by positivity)
    (price.trans (mul_le_mul_of_nonneg_left (by linarith [sm.δ_le (C := 2) (i := 5) (by linarith), sm.mul_m_le (i := 5) k₂])
      (comass_nonneg X.profile.profile))) (X.mean_le (by positivity) fun q i => by
      have pq := (stripOn_ne_zero.1 (x.ne_zero i pδ.le)).1.2
      rw [Z.pos_real] at pq
      rw [X.beyond_eq _ _ i]
      refine (integral_mono_ae (X.integrable_excess_hat _ _ i) (integrable_const (4 * e ^ 5)) ?_).trans (by simp)
      filter_upwards [X.ae_at i, x.frobenius q i] with v t ⟨hθ, g, eg⟩
      refine excess_hat_cellwise_le t f.1 f.1 (fun z => (cw z).2) (fun z => (cw z).2) fun z n => (Spec.excess_spec_le ..).trans ((excess_le_dist₂ ..).trans ?_)
      rw [x.β_eq] at n
      obtain ⟨hz, a₁, a₂⟩ := (stripOn_ne_zero.1 n).1
      obtain ⟨τ, -, near⟩ := h.gate _ (high n)
      have d₁ := near _ (high n) 1 (by simp)
      have d₂ := near _ (zone (mul_mem hz (inv_mem hθ)) (by
        rw [Z.pos_mul, Z.pos_inv, P.pos_θ, abs_le]; constructor <;> linarith [pq.1, pq.2, sm.mem.2])) g (by
        rw [T.mul _ hz, T.mul _ (mul_mem hz (inv_mem hθ)), chi_div T hz hθ, eg]; ring)
      have d₃ := h.small g (fun n => chi_ne_zero T hθ (by simp [eg, n])) (by rw [← eg, log_chi T hθ, P.pos_θ]; linarith [pq.1])
      rw [← _root_.dist_smul τ] at d₃
      rw [dist_comm] at d₂
      exact (dist_triangle4 _ (τ • Box g) (τ • Box 1) _).trans (by linarith)) fun z n => by
      obtain ⟨hz, a₁, a₂⟩ := (stripOn_ne_zero.1 n).1
      linarith [mem.2, (abs_le.1 (h.abs_rk (zone hz (by rw [abs_le]; constructor <;> linarith)))).1]
  obtain ⟨Y, y⟩ := exists_spread_of_law (l := e ^ 3) (s := rk (Box 1)) (e := e) (source T (-1 / 3) two_thirds) f.1 cw p
    (by rw [mass_source]; dsimp; linarith) x.bdl (fun t i => by
      have pt : 0 < t := lt_of_lt_of_le (by positivity) i.1
      have := (law pt (by rw [mass_source]; linarith [i.2])).trans (show _ ≤ 16 * (2 * T.w + 4) * e ^ 2 * t from
        le_trans (le_of_eq (by dsimp; ring)) (mul_le_mul_of_nonneg_left i.1 (by positivity)))
      have := abs_le.1 (le_of_mul_le_mul_right this pt)
      have a := sm.pow_le (C := 32 * (2 * T.w + 4)) (i := 1) (j := 2) k₃
      have b := sm.pow_le (C := 2) (i := 1) (j := 5) (by linarith)
      rw [abs_le]; constructor <;> linarith [mem.1, mem.2, this.1, this.2]) (Z.real (-c))
  simp only [shift_stripOn, inv_mul_cancel_right] at y
  exact ⟨Y, { y with ht_le := y.ht_le.trans (by rw [Flow.exp, Z.pos_real]; gcongr) }⟩

end FiniteCoverTheory.Generic.Prime

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem c6_add {x y : ℂ_[p]} {s : ℝ} (a : ‖x - y‖ ≤ s) (b : ‖y‖ ≤ s) : ‖x‖ ≤ s := by
  simpa using (norm_add_le_max _ _).trans (max_le a b)
theorem c6_tr {x y z : ℂ_[p]} {s : ℝ} (a : ‖x - z‖ ≤ s) (b : ‖y - z‖ ≤ s) : ‖x - y‖ ≤ s := by
  simpa using (padicComplex_norm_sub_le_max₄ _ _).trans (max_le a b)
theorem c6_le {x y e : ℂ_[p]} {t : ℝ} {k : ℕ} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (t0 : 0 ≤ t) (t1 : (p : ℝ)⁻¹ ≤ t ^ p ^ k) (h : ‖x ^ p ^ k - y ^ p ^ k - e‖ ≤ (p : ℝ)⁻¹) : ‖x - y‖ ≤ t ↔ ‖e‖ ≤ t ^ p ^ k := by
  have f := (r1_frob (Fact.out : p.Prime) k a b).trans (mul_le_of_le_one_right (norm_nonneg _) ((padicComplex_norm_sub_le_max₄ _ _).trans (max_le a b)))
  rw [padicComplex_norm_prime₄, norm_sub_rev] at f
  rw [norm_sub_rev] at h
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) t0 (pow_ne_zero k (Fact.out : p.Prime).ne_zero), ← norm_pow]
  exact ⟨c6_add ((c6_tr h f).trans t1), c6_add ((c6_tr f h).trans t1)⟩
theorem exists_unique_zero_of_limit {Z F : Type} (S : Z → Prop) (U : Z → ℂ_[p]) (ev θ : Z → F → ℂ_[p]) (A : F → ℝ → Prop) {r₀ B : ℝ} {t π o : ℂ_[p]} (t0 : 0 < ‖t‖) (p0 : 0 < ‖π‖) (p1 : ‖π‖ < 1) (B0 : 0 < B)
    (sur : ∀ c, ‖c - o‖ ≤ ‖t‖ → ∃ z, S z ∧ U z = c) (ser : ∀ z a, S z → A a r₀ → ∃ c : ℕ → ℂ_[p], c 1 * U z = θ z a ∧ ∀ z', S z' → HasSum (fun n => c n * (U z' - U z) ^ n) (ev z' a))
    (nrm : ∀ z a, S z → A a r₀ → (‖U z - o‖ ≤ ‖t‖ * ‖π‖ ^ 2 → ‖ev z a‖ ≤ B * (‖t‖ * ‖π‖ ^ 2)) ∧ (‖t‖ * ‖π‖ ^ 2 < ‖U z - o‖ → ‖ev z a‖ = B * ‖U z - o‖))
    (ex : ∀ r > 0, ∃ a, A a r ∧ A a r₀) (cl : ∀ z a r a' r', S z → A a r → A a' r' → ‖ev z a - ev z a'‖ ≤ max r r') :
    ∃ z, S z ∧ ‖U z - o‖ ≤ ‖t‖ * ‖π‖ ^ 2 ∧ (∀ a r, A a r → ‖ev z a‖ ≤ r) ∧ (∀ a, A a r₀ → ‖θ z a‖ = B * ‖U z‖) ∧ ∀ z', S z' → (∀ a r, A a r → ‖ev z' a‖ ≤ r) → U z' = U z := by
  have d1 : ‖t‖ * ‖π‖ ^ 2 < ‖t‖ * ‖π‖ := mul_lt_mul_of_pos_left (pow_lt_self_of_lt_one₀ p0 p1 one_lt_two) t0
  have d2 : ‖t‖ * ‖π‖ ≤ ‖t‖ := mul_le_of_le_one_right t0.le p1.le
  have d3 : ‖π‖ * (‖t‖ * ‖π‖) = ‖t‖ * ‖π‖ ^ 2 := by ring
  have d0 : 0 < ‖t‖ * ‖π‖ ^ 2 := by positivity
  generalize ‖t‖ * ‖π‖ ^ 2 = δ at *
  have su : ∀ z c, ‖U z - o‖ ≤ δ → ‖c‖ ≤ ‖t‖ → ∃ z', S z' ∧ U z' - U z = c ∧ U z' - o = c + (U z - o) := fun z c h i => by
    obtain ⟨z', a, e⟩ := sur (c + U z) (by rw [add_sub_assoc]; exact (norm_add_le_max _ _).trans (max_le i (h.trans (d1.le.trans d2))))
    exact ⟨z', a, by simp [e], by rw [e, add_sub_assoc]⟩
  have key : ∀ z a, S z → ‖U z - o‖ ≤ δ → A a r₀ → ∃ c, ‖c‖ = B ∧ c * U z = θ z a ∧ ∀ z', S z' → ‖U z' - U z‖ ≤ ‖t‖ * ‖π‖ → ‖ev z' a - ev z a - c * (U z' - U z)‖ ≤ B * ‖π‖ * ‖U z' - U z‖ := fun z a s h m => by
    obtain ⟨c, c1, c2⟩ := ser z a s m
    have mx := norm_coeff_le_maximum_principle (b := fun i => c i * t ^ i) (ε := B * ‖t‖) fun ω w => by
      have u : ‖t * ω‖ = ‖t‖ := by rw [norm_mul, w, mul_one]
      obtain ⟨z', s', e, f⟩ := su z _ h u.le
      have g : ‖U z' - o‖ = ‖t‖ := by rw [f, r1_add (by rw [u]; exact h.trans_lt (d1.trans_le d2)), u]
      exact ⟨_, by simpa only [e, mul_pow, mul_assoc] using c2 z' s', (g ▸ (nrm z' a s' m).2 (g ▸ d1.trans_le d2)).le⟩
    have lp : ∀ z', S z' → ‖U z' - U z‖ ≤ ‖t‖ * ‖π‖ → ‖ev z' a - ev z a - c 1 * (U z' - U z)‖ ≤ B * ‖π‖ * ‖U z' - U z‖ := fun z' s' i => by
      have := lipschitz_norm_series_sub_linear_part_le t0 d2 (V := B * ‖t‖) (fun n => by simpa using mx n) i (by rw [sub_self, norm_zero]; positivity) (c2 z' s') (c2 z s)
      rw [sub_self, sub_zero] at this
      convert this using 2
      field_simp
    refine ⟨c 1, ?_, c1, lp⟩
    obtain ⟨z', s', e, f⟩ := su z (t * π) h (norm_mul t π ▸ d2)
    have g : ‖U z' - o‖ = ‖t‖ * ‖π‖ := by rw [f, r1_add (by rw [norm_mul]; exact h.trans_lt d1), norm_mul]
    have i := lp z' s' (by rw [e, norm_mul])
    rw [e, norm_mul, mul_assoc, d3, sub_right_comm] at i
    have := norm_eq_of_norm_sub_lt_norm₂ ((norm_sub_rev _ _).trans_lt ((c6_add i ((nrm z a s m).1 h)).trans_lt (by rw [(nrm z' a s' m).2 (g ▸ d1), g]; gcongr)))
    rw [(nrm z' a s' m).2 (g ▸ d1), g, norm_mul, norm_mul] at this
    exact mul_right_cancel₀ (by positivity) this
  have iso : ∀ z z' a, S z → S z' → ‖U z - o‖ ≤ δ → ‖U z' - o‖ ≤ δ → A a r₀ → ‖ev z' a - ev z a‖ = B * ‖U z' - U z‖ := fun z z' a s s' h h' m => by
    obtain ⟨c, c1, -, c2⟩ := key z a s h m
    have := c2 z' s' ((c6_tr h' h).trans d1.le)
    obtain e | e := (norm_nonneg (U z' - U z)).eq_or_lt
    · simpa [norm_eq_zero.1 e.symm] using this
    rw [← c1, ← norm_mul]
    refine norm_eq_of_norm_sub_lt_norm₂ (this.trans_lt ?_)
    rw [norm_mul, c1]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right B0 p1) e
  choose a a1 a2 using fun k : ℕ => ex (B * δ * ‖π‖ ^ (k + 1)) (by positivity)
  have mo : ∀ {i j : ℕ}, i ≤ j → B * δ * ‖π‖ ^ j ≤ B * δ * ‖π‖ ^ i := fun h => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p0.le p1.le h) (by positivity)
  have : ∀ k : ℕ, ∃ z, S z ∧ ‖U z - o‖ ≤ δ ∧ ‖ev z (a k)‖ ≤ B * δ * ‖π‖ ^ k := fun k => by
    induction k with
    | zero =>
      obtain ⟨z, s, e⟩ := sur o (by simp)
      have : ‖U z - o‖ ≤ δ := by simp [e, d0.le]
      exact ⟨z, s, this, by simpa using (nrm z _ s (a2 0)).1 this⟩
    | succ k ih =>
      obtain ⟨z, s, h, i⟩ := ih
      obtain ⟨c, c1, -, c2⟩ := key z _ s h (a2 k)
      have u : ‖-ev z (a k) / c‖ ≤ δ * ‖π‖ ^ k := by rwa [norm_div, norm_neg, c1, div_le_iff₀' B0, ← mul_assoc]
      have u' := u.trans (mul_le_of_le_one_right d0.le (pow_le_one₀ p0.le p1.le))
      obtain ⟨z', s', e, f⟩ := su z _ h (u'.trans (d1.le.trans d2))
      have := c2 z' s' (e ▸ u'.trans d1.le)
      rw [e, mul_div_cancel₀ _ (norm_pos_iff.1 (c1 ▸ B0)), sub_neg_eq_add, sub_add_cancel] at this
      refine ⟨z', s', f ▸ (norm_add_le_max _ _).trans (max_le u' h), c6_add ((cl _ _ _ _ _ s' (a1 _) (a1 k)).trans (max_le (mo (by omega)) le_rfl)) (this.trans ?_)⟩
      exact (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq (by ring)
  choose z s h i using this
  have i' : ∀ n N, N ≤ n → ‖ev (z n) (a N)‖ ≤ B * δ * ‖π‖ ^ N := fun n N l =>
    c6_add ((cl _ _ _ _ _ (s n) (a1 _) (a1 n)).trans (max_le (mo (by omega)) (mo (by omega)))) ((i n).trans (mo l))
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one p0.le p1
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (s := fun n => U (z n)) (fun N => δ * ‖π‖ ^ N) (fun n m N u w => by
    rw [dist_eq_norm, ← mul_le_mul_iff_right₀ B0, ← iso _ _ _ (s m) (s n) (h m) (h n) (a2 N), ← mul_assoc]
    exact (padicComplex_norm_sub_le_max₄ _ _).trans (max_le (i' _ _ u) (i' _ _ w))) (by simpa using lim.const_mul δ))
  have hy : ‖c - o‖ ≤ δ := le_of_tendsto' (hc.sub_const o).norm h
  obtain ⟨y, sy, rfl⟩ := sur c (hy.trans (d1.le.trans d2))
  have y1 : ∀ N, ‖ev y (a N)‖ ≤ B * δ * ‖π‖ ^ N := fun N => by
    have := ge_of_tendsto (b := ‖ev y (a N)‖) (((hc.const_sub (U y)).norm.const_mul B).add_const (B * δ * ‖π‖ ^ N)) ((eventually_ge_atTop N).mono fun n l => by
      rw [← iso _ _ _ (s n) sy (h n) hy (a2 N)]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add_right (i' n N l) _))
    simpa using this
  refine ⟨y, sy, hy, fun b r m => ?_, fun b m => ?_, fun y' s' w => ?_⟩
  · have := ge_of_tendsto' (b := ‖ev y b‖) ((tendsto_const_nhds (x := r)).max (lim.const_mul (B * δ))) fun N =>
      c6_add ((cl _ _ _ _ _ sy m (a1 N)).trans (max_le_max_left _ (mo (by omega)))) ((y1 N).trans (le_max_right _ _))
    rwa [mul_zero, max_eq_left (by simpa using cl _ _ _ _ _ sy m m)] at this
  · obtain ⟨c, c1, c2, -⟩ := key y b sy hy m
    rw [← c2, norm_mul, c1]
  have h' : ‖U y' - o‖ ≤ δ := not_lt.1 fun l => by
    have := (w _ _ (a1 0)).trans (mo (Nat.zero_le _))
    rw [(nrm _ _ s' (a2 0)).2 l, pow_zero, mul_one, mul_le_mul_iff_right₀ B0] at this
    exact l.not_ge this
  have := ge_of_tendsto' (b := B * ‖U y' - U y‖) (lim.const_mul (B * δ)) fun N => by
    rw [← iso _ _ _ sy s' hy h' (a2 N)]
    exact (padicComplex_norm_sub_le_max₄ _ _).trans (max_le ((w _ _ (a1 N)).trans (mo (by omega))) (y1 N))
  rw [mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this B0))
theorem c6_geo (pt : DiscPointsLemma) (mx : PoleRemovalLemma) (ky : KummerRootsExist₂) (c3 : C3) : ForAllCyclicDiscData fun p _ Y T v D x ζ τ _ _ W s => ∀ (O : OpenSubgroup Y.Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]) (j k : ℕ) u U, Continuous l → IsLevelParameter T x ζ τ W j u → IsLevelParameter T x ζ τ W (j + k) U →
    (∀ z, IsPointOverUnramifiedPoint T v x W z → (∀ a ∈ DiscRegularFunctions₂ T x W, ‖z (a * D s / (p ^ (j + k) * D U / U))‖ = ‖z a‖) ∧ ∀ z', IsPointOverUnramifiedPoint T v x W z' → ‖z U ^ p ^ k - z' U ^ p ^ k‖ = ‖z u - z' u‖) ∧
    (∃ M > 0, ∀ z, IsDiscPoint₂ T x W z → ∀ a ∈ DiscRegularFunctions₂ T x W, ‖z (th T D U a)‖ ≤ ‖z (D a / D s)‖ * M) ∧ (∀ r > 0, ∃ a, IsFormApproximation T v D x ζ W s l a r) ∧
    ∀ z a r a' r', IsDiscPoint₂ T x W z → IsFormApproximation T v D x ζ W s l a r → IsFormApproximation T v D x ζ W s l a' r' → ‖z a - z a'‖ ≤ max r r' := by
  intro p _ Y T v D x h1 h2 h3 h4 h5 ζ O₀ gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm O l j k u U cl uu UU
  obtain ⟨dr, -, pt, pv⟩ := pt p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨_, -, K, mx⟩ := mx p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  replace ky := fun m => (ky p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz m).1 l cl
  replace c3 := (c3 p Y T v D x h1 h2 h3 h4 h5 ζ O₀ gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm).2
  obtain ⟨-, u2, u3, u4, -, u5⟩ := (c3 j uu.1).2 u uu
  obtain ⟨U1, U2, U3, -⟩ := (c3 _ UU.1).2 U UU
  have rm : ∀ {a b}, a ∈ DiscRegularFunctions₂ T x W → b ∈ DiscRegularFunctions₂ T x W → a * b ∈ DiscRegularFunctions₂ T x W := fun u w => (pt _).2 fun V h => mul_mem ((pt _).1 u V h) ((pt _).1 w V h)
  have rs : ∀ {a b}, a ∈ DiscRegularFunctions₂ T x W → b ∈ DiscRegularFunctions₂ T x W → a - b ∈ DiscRegularFunctions₂ T x W := fun u w => (pt _).2 fun V h => sub_mem ((pt _).1 u V h) ((pt _).1 w V h)
  have rp : ∀ {a}, a ∈ DiscRegularFunctions₂ T x W → ∀ n : ℕ, a ^ n ∈ DiscRegularFunctions₂ T x W := fun u n => (pt _).2 fun V h => pow_mem ((pt _).1 u V h) n
  have rc : ∀ c : Qb p, algebraMap _ _ c ∈ DiscRegularFunctions₂ T x W := fun c => (pt _).2 fun V h => h.1.2 _ (isAlgebraic_algebraMap c)
  have r1 : (p : T.KK) ∈ DiscRegularFunctions₂ T x W := by simpa using rc p
  have r2 : (p : T.KK)⁻¹ ∈ DiscRegularFunctions₂ T x W := by simpa using rc (p : Qb p)⁻¹
  have zp : ∀ {u a}, IsDiscPoint₂ T x W u → a ∈ DiscRegularFunctions₂ T x W → ∀ n : ℕ, u (a ^ n) = u a ^ n := fun u w n => by
    induction n with
    | zero => simpa [PadicComplex.coe_eq] using u.1 1
    | succ n i => rw [pow_succ, (u.2.1 _ (rp w n) _ w).2, i, pow_succ]
  have un : ∀ {z a}, IsDiscPoint₂ T x W z → a ∈ DiscRegularFunctions₂ T x W → a⁻¹ ∈ DiscRegularFunctions₂ T x W → v a = 1 → ‖z a‖ = 1 := fun {z a} h i i' e => by
    have := congrArg norm (h.2.1 _ i _ i').2
    rw [mul_inv_cancel₀ (v.ne_zero_iff.1 (e ▸ one_ne_zero)), ← pow_zero a, zp h i, pow_zero, norm_one, norm_mul] at this
    exact le_antisymm (e ▸ (pv z h).1 a i) (this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (((pv z h).1 _ i').trans_eq (by rw [map_inv₀, e, inv_one]))))
  have s0 : D s ≠ 0 := fun e => by simp [e] at wm
  have s1 : v (D s) = 1 := by
    have a := co.1.1 _ ((W.valuation_le_one_iff _).1 wm.le)
    have b := co.1.1 (m / D s)⁻¹ ((W.valuation_le_one_iff _).1 (by rw [map_inv₀, wm, inv_one]))
    rw [inv_div, map_div₀, lg.1, div_one] at b
    rw [map_div₀, lg.1, div_le_one (v.pos s0)] at a
    exact le_antisymm b a
  obtain ⟨p0, U0⟩ := mul_ne_zero_iff.1 (v.ne_zero_iff.1 (U3 ▸ one_ne_zero))
  replace p0 := ne_zero_pow UU.1 p0
  have u0 := (mul_ne_zero_iff.1 (v.ne_zero_iff.1 (u3 ▸ one_ne_zero))).2
  have V0 := UU.2.1.1
  refine ⟨fun z h => ⟨fun a i => ?_, fun z' h' => ?_⟩, ⟨v (D s / D U * U), v.pos (by simp [s0, U0, V0]), fun z h a i => ?_⟩, fun r r0 => ?_, fun z a r a' r' h i i' => ?_⟩
  · have k1 : D s / (p ^ (j + k) * D U / U) ∈ DiscRegularFunctions₂ T x W := by
      convert rm (rm U2 UU.2.2.1) (rp r2 (j + k)) using 1
      rw [inv_pow]; field_simp
    rw [mul_div_assoc, (h.1.2.1 _ i _ k1).2, norm_mul, un h.1 k1 _ (by rw [map_div₀, map_div₀, s1, U3, U1]; simp), mul_one]
    convert rm (rm (rp r1 (j + k)) (dr _ UU.2.2.1)) UU.2.2.2.1 using 1
    field_simp
  · have f := rp UU.2.2.1 (p ^ k)
    obtain ⟨c, -, c1, -, c2⟩ := u5 _ f fun d i => by
      obtain ⟨e, he⟩ : p ^ j ∣ (τ d).toAdd.appr (j + k) := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff, Int.cast_natCast]
        simpa using dvd_sub (Ideal.mem_span_singleton.1 i.2) ((pow_dvd_pow _ (Nat.le_add_right j k)).trans (Ideal.mem_span_singleton.1 (PadicInt.appr_spec (j + k) (τ d).toAdd)))
      have := UU.2.1.2 ⟨d, trivial⟩
      rw [map_pow, this, _root_.smul_pow, ← pow_mul, show ((τ.comp (⊤ : Subgroup _).subtype) ⟨d, trivial⟩) = τ d from rfl, he, mul_right_comm, ← pow_add, pow_mul, (hz _).1.pow_eq_one, one_pow, one_smul]
    have cb : ∀ n, ‖(c n : ℂ_[p])‖ ≤ 1 := fun n => by
      rw [PadicComplex.norm_extends]; exact (c1.2 ⟨n, rfl⟩).trans_eq (by rw [map_pow, U1, one_pow])
    have e : D (U ^ p ^ k) / D u = U ^ (p ^ k - 1) * (p ^ (j + k) * D U) / (p ^ j * D u) := by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, pow_add]; push_cast; field_simp
    have g := un (a := D (U ^ p ^ k) / D u) h.1 (by convert rm (dr _ f) u2 using 1; field_simp)
      (by convert rm (rm (dr _ uu.2.2.1) U2) (rm (rp r2 k) (rp UU.2.2.2.1 (p ^ k - 1))) using 1; rw [e, inv_pow, inv_pow, pow_add]; field_simp) (by rw [e, map_div₀, map_mul, U3, u3, map_pow, U1]; simp)
    have z1 := (u4 _).2 ⟨z, h, rfl⟩
    have z2 := max_lt z1 ((u4 _).2 ⟨z', h', rfl⟩)
    have c3 := norm_sub_le_of_hasSum_tail (c2 z h).2 (ε := ‖z u - 1‖) fun n => by
      rw [norm_mul, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (mul_le_one₀ (norm_natCast_le_one _ _) (norm_nonneg _) (cb _))).trans (pow_le_of_le_one (norm_nonneg _) z1.le n.succ_ne_zero)
    have c4 := norm_eq_of_norm_sub_lt_norm₂ ((norm_sub_rev _ _).trans_lt (c3.trans_lt (g ▸ z1)))
    rw [g, zero_add, Nat.cast_one, one_mul] at c4
    have := lipschitz_norm_series_sub_linear_part_le one_pos z2.le (V := 1) (fun n => by simpa using cb n) (le_max_left _ _) (le_max_right _ _) (c2 z h).1 (c2 z' h').1
    rw [zp h.1 UU.2.2.1, zp h'.1 UU.2.2.1, sub_sub_sub_cancel_right, one_mul, one_pow, div_one] at this
    obtain e | e := (norm_nonneg (z u - z' u)).eq_or_lt
    · simpa [norm_eq_zero.1 e.symm] using this
    have n : ‖c 1 * (z u - z' u)‖ = ‖z u - z' u‖ := by rw [norm_mul, c4, one_mul]
    exact (norm_eq_of_norm_sub_lt_norm₂ (this.trans_lt ((mul_lt_of_lt_one_left e z2).trans_eq n.symm))).trans n
  · have k1 := rm U2 UU.2.2.1
    rw [show th T D U a = D a / D s * (D s / D U * U) by unfold th; field_simp, (h.2.1 _ (dr a i) _ k1).2, norm_mul]
    exact mul_le_mul_of_nonneg_left ((pv z h).1 _ k1) (norm_nonneg _)
  · obtain ⟨n, e⟩ := ((tendsto_const_nhds (x := K)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p))).eventually (ge_mem_nhds r0) |>.exists
    obtain ⟨y, hy⟩ := ky n
    obtain ⟨a, i, -⟩ := mx l n y cl hy
    exact ⟨a, i.1, i.2.1, cl, i.2.2.2.mono fun _ o y w => (o y w).trans_le e⟩
  obtain ⟨n, e, e'⟩ := (i.2.2.2.and i'.2.2.2).exists
  obtain ⟨y, hy⟩ := ky n
  have := (h.2.1 _ (rs i.1 i'.1) _ i'.1).1
  rw [sub_add_cancel, ← sub_eq_iff_eq_add] at this
  rw [this]
  refine ((pv z h).1 _ (rs i.1 i'.1)).trans (.trans ?_ ((h2 _ _).trans (max_le_max (v.map_sub _ _ ▸ (e y hy).le) (e' y hy).le)))
  rw [sub_add_sub_cancel, ← sub_mul, map_mul, s1, mul_one]
end ProPGrothendieck.CurveTowers.C

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part17
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.OneUnitProducts

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.V Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
theorem l1_dn {p N : ℕ} (hp : 2 ≤ p) {β : ℝ} (b : 1 < β) {x : ℕ → ℝ} (h : ∀ a ≥ N, (β < x a → x (a + 1) ^ p = x a ∨ (p : ℝ) ^ 2 * x (a + 1) ≤ x a) ∧ (x a ≤ β → x (a + 1) ≤ β)) :
    ∀ᶠ a in atTop, x a ≤ β := by
  obtain ⟨M, m, e⟩ : ∃ M ≥ N, x M ≤ β := by
    by_contra o
    push Not at o
    have g : (1 : ℝ) < min β 2 := lt_min b one_lt_two
    have p2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have s : ∀ a ≥ N, min β 2 * x (a + 1) ≤ x a := fun a n => by
      have y := o (a + 1) (by omega)
      rcases (h a n).1 (o a n) with e | e
      · have := pow_le_pow_right₀ (b.trans y).le hp
        nlinarith [min_le_left β 2]
      · refine le_trans (mul_le_mul_of_nonneg_right ((min_le_right β 2).trans (by nlinarith)) (by linarith)) e
    have r : ∀ n, min β 2 ^ n * x (N + n) ≤ x N := fun n => by
      induction n with
      | zero => simp
      | succ n i =>
        rw [pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (s (N + n) (by omega)) (by positivity)).trans i
    obtain ⟨n, e⟩ := pow_unbounded_of_one_lt (x N) g
    have := r n
    have := o (N + n) (by omega)
    have : 0 < min β 2 ^ n := by positivity
    nlinarith
  refine eventually_atTop.2 ⟨M, fun a n => ?_⟩
  induction a, n using Nat.le_induction with
  | base => exact e
  | succ a n i => exact (h a (by omega)).2 i
theorem l1_up {p N : ℕ} (hp : 2 ≤ p) {c : ℝ} (c0 : 0 < c) (c1 : c < 1) {d : ℕ → ℝ} (d0 : ∀ a, 0 ≤ d a) (n0 : 0 < d N) (h : ∀ a ≥ N, d a ≤ d (a + 1) * max (d (a + 1)) c ^ (p - 1)) :
    ∃ δ > (0 : ℝ), ∀ᶠ a in atTop, δ ≤ d a ^ p ^ a := by
  have s : ∀ a ≥ N, d (a + 1) ≤ c → d a ≤ c * d (a + 1) := fun a n o => by
    have := h a n
    rw [max_eq_right o, mul_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one c0.le c1.le (by omega)) (d0 _))
  obtain ⟨M, m, e⟩ : ∃ M ≥ N, c < d M := by
    by_contra o
    push Not at o
    have r : ∀ n, d N ≤ c ^ n * d (N + n) := fun n => by
      induction n with
      | zero => simp
      | succ n i =>
        rw [pow_succ, mul_assoc]
        exact i.trans (mul_le_mul_of_nonneg_left (s (N + n) (by omega) (o _ (by omega))) (by positivity))
    obtain ⟨n, e⟩ := exists_pow_lt_of_lt_one n0 c1
    have := r n
    have := o (N + n) (by omega)
    have : 0 < c ^ n := by positivity
    nlinarith
  refine ⟨d M ^ p ^ M, pow_pos (c0.trans e) _, eventually_atTop.2 ⟨M, fun a n => ?_⟩⟩
  suffices c < d a ∧ d M ^ p ^ M ≤ d a ^ p ^ a from this.2
  induction a, n using Nat.le_induction with
  | base => exact ⟨e, le_rfl⟩
  | succ a n i =>
    have q : c < d (a + 1) := lt_of_not_ge fun o => by nlinarith [s a (by omega) o, i.1]
    have := h a (by omega)
    rw [max_eq_left q.le, mul_pow_sub_one (by omega)] at this
    refine ⟨q, i.2.trans ?_⟩
    rw [pow_succ', pow_mul]
    exact pow_le_pow_left₀ (d0 _) this _
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_primitiveRoot_sub_one_bounds (o : p ≠ 2) {ζ : ℕ → Qb p} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (n : ℕ) :
    (p : ℝ)⁻¹ < ‖ζ (n + 1) - 1‖ ∧ ‖ζ (n + 1) - 1‖ < 1 ∧ ‖ζ (n + 2) - 1‖ ^ p = ‖ζ (n + 1) - 1‖ := by
  have p2 := hp.out.two_le
  have q : (p : ℝ)⁻¹ < ‖ζ (n + 1) - 1‖ ∧ ‖ζ (n + 1) - 1‖ < 1 := by
    induction n with
    | zero =>
      have e := ProPGrothendieck.CurveTowers.C.norm_prime_eq_norm_primitiveRoot_sub_one_pow (p := p) (ζ := ζ 1) (by simpa using (z 1).1)
      rw [ProPGrothendieck.CurveTowers.C.norm_natCast_prime_eq_inv₂] at e
      have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
      have l : ‖ζ 1 - 1‖ < 1 := lt_of_pow_lt_pow_left₀ (p - 1) zero_le_one (by rw [← e, one_pow]; exact inv_lt_one_of_one_lt₀ p1)
      have l0 : 0 < ‖ζ 1 - 1‖ := (norm_nonneg _).lt_of_ne fun h => by
        rw [← h, zero_pow (by omega)] at e
        exact (inv_pos.2 (zero_lt_one.trans p1)).ne' e
      exact ⟨e ▸ pow_lt_self_of_lt_one₀ l0 l (by omega), l⟩
    | succ n i =>
      have e := ProPGrothendieck.ForallProSigmaSurfaceQuotients.H.norm_sub_one_pow_eq_of_norm_pow_sub_one hp.out (y := ζ (n + 2)) i.2.le (ProPGrothendieck.CurveTowers.C.norm_natCast_prime_eq_inv₂ (p := p) ▸ i.1) (by rw [(z _).2])
      have l : ‖ζ (n + 2) - 1‖ < 1 := lt_of_pow_lt_pow_left₀ p zero_le_one (by rw [e, one_pow]; exact i.2)
      exact ⟨i.1.trans_le (e ▸ pow_le_of_le_one (norm_nonneg _) l.le (by omega)), l⟩
  exact ⟨q.1, q.2, ProPGrothendieck.ForallProSigmaSurfaceQuotients.H.norm_sub_one_pow_eq_of_norm_pow_sub_one hp.out q.2.le (ProPGrothendieck.CurveTowers.C.norm_natCast_prime_eq_inv₂ (p := p) ▸ q.1) (by rw [(z _).2])⟩
theorem l1_two (o : p ≠ 2) : ‖(2 : Qb p)‖ = 1 := by
  have h := PadicAlgCl.norm_extends p ((2 : ℕ) : ℚ_[p])
  rw [map_natCast, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 o)] at h
  exact_mod_cast h
theorem l1_st {x y : Qb p} {β c : ℝ} (b : 1 < β) (c1 : c < 1) (h : ‖x‖ ≤ β) (e : ‖y ^ p - x‖ ≤ c) : ‖y‖ ≤ β := by
  have := IsUltrametricDist.norm_add_le_max (y ^ p - x) x
  rw [sub_add_cancel, norm_pow] at this
  refine le_of_not_gt fun o => ?_
  exact ((max_le (by linarith) h).trans_lt (o.trans_le (le_self_pow₀ (b.trans o).le hp.out.ne_zero))).not_ge this
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]}
theorem l1_mem {a k : ℕ} {d : Y.Q} : d ∈ TowerLevelSubgroup t t' a k ↔ (p : ℤ_[p]) ^ a ∣ (t d).toAdd ∧ (p : ℤ_[p]) ^ k ∣ (t' d).toAdd := by
  simp only [← Ideal.mem_span_singleton]
  rfl
theorem l1_op (A : IsUnramifiedClassBasis T t t') (a k : ℕ) : ∃ U : OpenSubgroup Y.Q, t.ker ⊓ t'.ker ≤ U ∧ U.toSubgroup = TowerLevelSubgroup t t' a k := by
  have o : ∀ n : ℕ, IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} := fun n => by
    simp only [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
    exact isOpen_lt continuous_norm continuous_const
  refine ⟨⟨TowerLevelSubgroup t t' a k, ?_⟩, fun d m => l1_mem.2 ?_, rfl⟩
  · convert ((o a).preimage (continuous_toAdd.comp A.2.1)).inter ((o k).preimage (continuous_toAdd.comp A.2.2.1)) using 1
    exact Set.ext fun d => l1_mem
  · rw [show t d = 1 from m.1, show t' d = 1 from m.2]
    simp
theorem isPlace_translate_valuationSubring {V : ValuationSubring T.KK} (v : IsPlaceTrivialOnConstants (Qb p) V) (d : Y.Q) : IsPlaceTrivialOnConstants (Qb p) (mv T d V) := by
  refine ⟨fun e => v.1 (eq_top_iff.2 fun x _ => ?_), fun x a => v.2 _ ?_⟩
  · have : T.af d x ∈ mv T d V := e ▸ ValuationSubring.mem_top _
    simpa [mv] using this
  · exact a.algHom (AlgEquiv.ofRingEquiv (f := T.af d) (T.lin.1 d)).symm.toAlgHom
theorem l1_of : W.W2 → W.SizesBecomeSmall → W.OneStepIsFrobenius → W.L1 := by
  intro w2 sd sp p hp Y T t t' e A ok v ζ na vc z α k u w N hu hw
  obtain ⟨β, b, c, sp⟩ := sp p
  obtain ⟨c0, c1, sp⟩ := sp p Y T t t' e A ok v ζ na vc z rfl
  have p2 := hp.out.two_le
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  replace c0 := (inv_pos.2 p0).trans_le c0
  replace c1 := c1.trans (norm_primitiveRoot_sub_one_bounds Y.odd z 1).2.1
  have H := (sd p Y T t t' e A ok v ζ na vc z α k N √β (Real.lt_sqrt_of_sq_lt (by simpa using b))).mono fun a h => h.elim fun s h =>
    (sp α k a s u w N h.1 ((pow_le_pow_left₀ (v.nonneg _) h.2 2).trans_eq (by rw [mul_pow, Real.sq_sqrt (by linarith)])) hu hw).2
  clear sp sd
  have W := fun a => (l1_op A a k).elim fun U h => (h.2 ▸ And.intro (w2 p Y T t t' e A ok U h.1) (ok.2.2 U h.1) :)
  have bd : ∀ V, AreApartOnHighLevels t t' k e.O V → ∀ᶠ a in atTop, ‖u V a‖ ≤ β := fun V h => by
    obtain ⟨M, m⟩ := eventually_atTop.1 (H.and h.2.2)
    exact l1_dn p2 b (N := M) fun a n => have q := (m a n).1.2.2 V h.2.1 (m a n).2
      ⟨fun o => (q.1 o).imp_right And.left, fun o => l1_st b c1 o (q.2 o).1⟩
  have up : ∀ V V', AreApartOnHighLevels t t' k e.O V → AreApartOnHighLevels t t' k e.O V' → (∃ᶠ a in atTop, u V a ≠ u V' a) → ∃ δ > (0 : ℝ), ∀ᶠ a in atTop, δ ≤ ‖u V a - u V' a‖ ^ p ^ a := fun V V' h h' f => by
    obtain ⟨M, m⟩ := eventually_atTop.1 (H.and ((h.2.2.and (bd V h)).and (h'.2.2.and (bd V' h'))))
    obtain ⟨M', m', f⟩ := frequently_atTop.1 f M
    exact l1_up p2 c0 c1 (N := M') (fun _ => norm_nonneg _) (norm_pos_iff.2 (sub_ne_zero.2 f)) fun a n => have q := m a (le_trans m' n)
      ((q.1.2.2 V h.2.1 q.2.1.1).2 q.2.1.2).2.2 V' _ h'.2.1 q.2.2.1 q.2.2.2 rfl
  refine ⟨fun V h => ⟨⟨c, c1, (H.and (h.2.2.and (bd V h))).mono fun a q => ((q.1.2.2 V h.2.1 q.2.1).2 q.2.2).1⟩,
    ⟨c, c1, (H.and (h.2.2.and (bd V h))).mono fun a q => ((q.1.2.2 V h.2.1 q.2.1).2 q.2.2).2.1⟩, fun V' h' h'' => ?_⟩, fun d td td' => ?_⟩
  · by_cases f : ∃ᶠ a in atTop, u V a ≠ u V' a
    · obtain ⟨δ, d0, q⟩ := up V V' h h' f
      exact ⟨δ, d0, q.mono fun a q => q.trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)⟩
    have a0 : ∀ a, α a ≠ 0 := fun a => norm_pos_iff.1 (by rw [(N.2.2 a).1]; exact mul_pos (norm_pos_iff.2 N.2.1) (pow_pos p0 _))
    have sq : ∀ X, AreApartOnHighLevels t t' k e.O X → ∀ᶠ a in atTop, w X a ^ 2 = ∏ i, (u X a - u (e.E i) a) := fun X h => h.2.2.mono fun a q => by
      have := (w2_on.1 (((W a).1.1 _ _).2 ⟨X, h.2.1, q, rfl, rfl⟩)).2.2
      simp only [hu, hw, us, ws, Fin.prod_univ_three, (W a).2.2.2.2.1, div_pow, this, El.f]
      field_simp [a0 a]
      ring
    have g : ∀ᶠ a in atTop, w V a ≠ 0 ∧ w V a - w V' a = 2 * w V a := by
      filter_upwards [not_frequently.1 f, sq V h, sq V' h', h.2.2, h'.2.2, h''.2.2] with a f s s' q q' q''
      rw [not_not] at f
      have n : w V a ≠ w V' a := fun n => q'' (((W a).1.2.1 V V' h.2.1 h'.2.1 q q').2 (by
        simpa [hu, hw, us, ws, a0 a, div_left_inj'] using And.intro f n))
      rw [← f, ← s, eq_comm, sq_eq_sq_iff_eq_or_eq_neg, or_iff_right n] at s'
      exact ⟨fun o => n (by linear_combination 2 * o - s'), by linear_combination -s'⟩
    choose δ d0 q using fun i => up V (e.E i) h ⟨ok.1, ((W 0).2.2.2.2.2.1 i).1, .of_forall fun a => ((W a).2.2.2.2.2.1 i).2⟩ ((g.and (sq V h)).mono fun a q o =>
      pow_ne_zero 2 q.1.1 (q.2.trans (Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 o)))).frequently
    have D : 0 < ∏ i, δ i := Finset.prod_pos fun i _ => d0 i
    refine ⟨√(∏ i, δ i), Real.sqrt_pos.2 D, ?_⟩
    filter_upwards [g, sq V h, eventually_all.2 q] with a g s q
    refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
    rw [g.2, norm_mul, l1_two Y.odd, one_mul, ← pow_mul, mul_comm, pow_mul, ← norm_pow, s, norm_prod, ← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun i _ => (d0 i).le) fun i _ => q i
  obtain ⟨M, m⟩ := eventually_atTop.1 H
  refine eventually_atTop.2 ⟨M, fun s n a l => ?_⟩
  have r : ∀ a, d ^ p ^ s ∈ TowerLevelSubgroup t t' a k ↔ a ≤ s := fun a => by
    rw [l1_mem, map_pow t, map_pow t', td, td', one_pow, toAdd_pow, toAdd_ofAdd, nsmul_one, Nat.cast_pow, toAdd_one, and_iff_left (dvd_zero _)]
    exact pow_dvd_pow_iff (by exact_mod_cast hp.out.ne_zero) PadicInt.irreducible_p.not_isUnit
  obtain ⟨j, rfl⟩ : ∃ j, a = s + (j + 1) := ⟨a - s - 1, by omega⟩
  rw [Nat.add_sub_cancel_left]
  clear l
  induction j with
  | zero => exact (m s n).2.1 _ ((r s).2 le_rfl) (by rw [r]; omega)
  | succ j i =>
    obtain ⟨z1, z2, z3⟩ := norm_primitiveRoot_sub_one_bounds Y.odd z j
    have q := (m (s + (j + 1)) (by omega)).2.2 _ (isPlace_translate_valuationSubring ok.1 (d ^ p ^ s)) (by rw [(((W _).1.2.2 _).1 _ ok.1).1, r]; omega)
    rw [← add_assoc s (j + 1)]
    generalize u (mv T (d ^ p ^ s) e.O) (s + (j + 1)) = x, u (mv T (d ^ p ^ s) e.O) (s + (j + 1) + 1) = y at i q
    have z0 := (inv_pos.2 p0).trans z1
    have z4 : ‖ζ (j + 1) - 1‖ ^ 2 < 1 := pow_lt_one₀ z0.le z2 two_ne_zero
    have x1 : 1 < ‖x‖ := by nlinarith [norm_nonneg x]
    have E : ‖y‖ ^ p = ‖x‖ := by
      rcases lt_or_ge β ‖x‖ with o | o
      · refine (q.1 o).resolve_right fun o => ?_
        rw [inv_lt_iff_one_lt_mul₀ p0] at z1
        have := mul_le_mul_of_nonneg_right o.2 (sq_nonneg ‖ζ (j + 1) - 1‖)
        nlinarith
      · have l : ‖y ^ p - x‖ < ‖x‖ := (q.2 o).1.trans_lt (c1.trans x1)
        rw [← norm_pow, ← sub_add_cancel (y ^ p) x, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne, max_eq_right l.le]
    refine (pow_eq_one_iff_of_nonneg (by positivity) hp.out.ne_zero).1 ?_
    rw [mul_pow, E, ← pow_mul, mul_comm 2, pow_mul, z3, i]
end ProPGrothendieck.CurveTowers.U

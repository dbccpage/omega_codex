import Gln.GaussianModel.FiniteCovers.IsolatedValues.IsolatedAverage
import Gln.GaussianModel.FiniteCovers.IsolatedValues.ValueProbability
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.RegularComb
import Gln.GaussianModel.FiniteCovers.Probes.Crossing

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Entropy Probes Set Real MeasureTheory Filter
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} {n : ℕ} {Q Q' : ℝ}

theorem Push.IsLong.of_le {u : Push} (h : u.IsLong n Q') (l : Q ≤ Q') : u.IsLong n Q :=
  let ⟨ι, f, t, s, e, a, b⟩ := h
  ⟨ι, f, t, s, e, le_trans (by gcongr) a, b⟩

theorem ReadingData.IsLong.of_le {k : ReadingData} (h : k.IsLong n Q') (p : 0 < Q) (l : Q ≤ Q') : k.IsLong n Q :=
  h.imp id fun ⟨t, e, a, f⟩ => ⟨t, e, le_trans (by gcongr) a, f.weaken (div_le_div_of_nonneg_left k.zero_le_cap p l)⟩

theorem Comb.passes_error (c : Comb) (i) : c.w * 1 / c.b ^ 2 + c.b ^ 2 * (c.b ^ 2 * toleranceBound c.b + c.h i * c.ℓ) ≤ 6 / c.b := by
  have b := c.b_pos
  have w : (c.w : ℝ) / c.b ^ 2 ≤ 3 / c.b := (div_le_div_of_nonneg_right c.w_le (by positivity)).trans_eq (by field_simp)
  linear_combination w + c.pow_mul_tol_le (i := 4) (j := 1) (by simp) + 2 * c.pow_mul_tol_le (i := 3) (j := 1) (by simp) +
    mul_le_mul_of_nonneg_left (c.mass_le i) (sq_nonneg (c.b : ℝ))

namespace Scene
variable (S : Scene P)

theorem sum_log_le : ∃ C : ℕ, ∀ ⦃c : Comb⦄ ⦃m : Fin c.J → Mark P⦄ ⦃t i Q n k k' κ⦄ (M : Model S.G (Box S.D n)) (x : Fin c.J → ReadingData) ⦃T : Finset Nat.Primes⦄,
    c.Bounded Q → 100 ≤ c.b → c.b ^ C ≤ 2 ^ n → 0 ≤ c.ξ i → κ ∈ Ioc 0 (n : ℝ) → m i = c.free → (∀ j, x j = k ∨ x j = k') →
    (∀ j ≠ i, m j = S.mark M (x j) (κ / log 2)) → (∀ x, x = k ∨ x = k' → x.cap ≤ κ ∧ x.Tame n ∧ (S.a = 0 ∨ n ≤ Q ∨ x.IsLong n (Q ^ C))) →
    C / c.b < c.lean c.w (c.marking m t) i (S.mark M k (κ / log 2)) - c.lean c.w (c.marking m t) i (S.mark M k' (κ / log 2)) →
    (∀ p ∈ T, p ∈ P.good ∧ ∃ z, P.IsPower p z ∧ C * S.a * Z.pos z ≤ n ∧ ∃ u E, Turns k k' u n (toleranceBound c.b * κ) (S.f z) ∧
      (S.a = 0 ∨ n ≤ Q ∨ u.IsLong n (Q ^ C)) ∧ c.IsNegligiblePrimeSet E (Z.pos z) ∧
      ∀ j ≠ i, ∀ q ∈ deviatingPrimes P.toLocal S.f (x j) (toleranceBound c.b * κ) (range u.u), |log q - (Z.pos z + c.ξ i - c.ξ j)| ≤ c.ℓ → q ∈ E) →
    ∑ p ∈ T, log p ≤ Q ^ C := by
  obtain ⟨C₀, three, cheapMark, isBoundedTestFunction_comp, probe⟩ := ((eventually_ge_atTop 3).and (S.representation_mark_bound.and (S.isBoundedTestFunction_test.and S.eventually_strip_isTestProfile))).exists
  obtain ⟨C₁, passes⟩ := P.passes
  obtain ⟨C₂, lean⟩ := S.lean_le
  obtain ⟨N, likely⟩ := S.toCoef.exists_likely P
  obtain ⟨e, he⟩ : ∃ e, e = (C₀ + 1) * (11 * C₀ + 1 + (C₁ + C₂)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = N + 2 * e + 6 * C₁ + C₂ + 2 * C₀ := ⟨_, rfl⟩
  refine ⟨C, fun c m t i Q n k k' κ M x T B hb level ξ cap free which marks ok leans isolated => ?_⟩
  have p := B.pos
  have b := c.b_pos
  have two : 2 ≤ Q := by linarith [B.large]
  have one : 1 ≤ Q := by linarith
  have n2 : 2 ≤ n := le_trans (by omega) ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left c.two_le _).trans level))
  have B₂ := B.pow (n := C₀ + 1) (by simp)
  have l₂ : Q ≤ Q ^ (C₀ + 1) := le_self_pow₀ one (by simp)
  have X {j} (l : j ≤ 11 * C₀ + 1 + (C₁ + C₂)) : (Q ^ (C₀ + 1)) ^ j ≤ Q ^ e := by
    rw [he, pow_mul]; exact pow_le_pow_right₀ (one.trans l₂) l
  have eC : Q ^ e ≤ Q ^ C := pow_le_pow_right₀ one (by omega)
  have thin : (Q ^ C₀)⁻¹ ≤ Q⁻¹ ^ 2 * Q⁻¹ := by rw [← pow_succ, inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one three)
  have mass : (Q ^ (C₀ + 1))⁻¹ ≤ (Q ^ C₀)⁻¹ * c.ℓ := by rw [pow_succ, mul_inv]; gcongr; exact B.ℓ
  have h₂ : (Q ^ (C₀ + 1))⁻¹ ≤ (Q ^ C₀)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by simp))
  generalize Q ^ (C₀ + 1) = Q₂ at B₂ l₂ X mass h₂
  have p₂ := B₂.pos
  have l₃ : Q ≤ Q₂ ^ 11 := l₂.trans (le_self_pow₀ (one.trans l₂) (by simp))
  have long : (Q₂ ^ 11) ^ C₀ ≤ Q ^ C := by rw [← pow_mul]; exact (X (by omega)).trans eC
  have hw : (c.w : ℝ) ∈ Icc 2 Q := by simpa using B.b
  have bounds := (B.mono l₃).bounds (w := c.w) ⟨hw.1, hw.2.trans l₃⟩
  have cheap {x} (h : x = k ∨ x = k') : (S.mark M x (κ / log 2)).IsStepwiseBoundedMark C₀ (Q₂ ^ 11) :=
    cheapMark M n2 (two.trans l₃) (div_le_div_of_nonneg_right (ok x h).1 (by positivity)) ((ok x h).1.trans cap.2) (ok x h).2.1
      ((ok x h).2.2.imp id (.imp (·.trans l₃) (·.of_le (by positivity) long)))
  have ne {j} (h : m j ≠ c.free) : j ≠ i := fun e => h (e ▸ free)
  have R1 : 1 ≤ Q₂ ^ (11 * C₀ + 1) := one_le_pow₀ (one.trans l₂)
  have scale {J : ℝ} (l : J ≤ Q₂) : J * (Q₂ ^ 11) ^ C₀ ≤ Q₂ ^ (11 * C₀ + 1) ∧ J * (Q₂ ^ 11)⁻¹ ≤ Q₂⁻¹ ^ 10 :=
    ⟨by rw [pow_succ' Q₂ (11 * C₀), pow_mul]; gcongr, (mul_le_mul_of_nonneg_right l (by positivity)).trans_eq (by field_simp)⟩
  have cost := (Comb.nearBdl_poly (m := m) (t := t) (C := C₀) (by positivity) fun j h => ⟨marks j (ne h) ▸ cheap (which j), bounds j⟩).mono
    (scale B₂.J).1 (scale B₂.J).2
  have δ := B.ℓ.trans c.ℓ_le
  have obj51 : (100 : ℝ) ≤ c.b := by exact_mod_cast hb
  have most := passes (M := c.marking m t) (w := c.w) (h := c.h i) (h' := (Q ^ C₀)⁻¹) (ξ := c.ξ i) (ℓ := c.ℓ) (η := toleranceBound c.b) (Q := Q₂) (b := c.b ^ 2)
    (σ := 1) (m := (S.mark M k (κ / log 2)).y) (m' := (S.mark M k' (κ / log 2)).y)
    ⟨⟨by linarith [c.mass_le_one i, hw.1], hw.2.trans l₂⟩,
      le_trans (by simpa using c.pow_mul_tol_le (i := 0) (j := 1) (by simp)) ((inv_anti₀ (by norm_num) obj51).trans (by norm_num)),
      ⟨B₂.ℓ, c.ℓ_le⟩, ⟨h₂, thin.trans (by gcongr; exact (B.h i).1)⟩, (B₂.h i).2, B₂.ξ i⟩
    R1 (by nlinarith [c.w_le]) (c.free_tooth free le_rfl) cost (by
      have key {x} (h : x = k ∨ x = k') := And.intro (S.cellIn_mark M x (κ / log 2)) <| And.intro
        (fun z => pow_le_one₀ (n := 2) (Flag.norm_nonneg _) (S.mark_norm_le M (k := x) (div_le_div_of_nonneg_right (ok x h).1 (by positivity)) z))
        (((cheap h).flag (bounds i)).imp fun _ a => And.intro (a.1.trans ((one_mul _).ge.trans (scale (one.trans l₂)).2)) fun t =>
          And.intro (a.2 t).1 ((a.2 t).2.trans ((one_mul _).ge.trans (scale (one.trans l₂)).1)))
      rintro _ (rfl | rfl)
      exacts [key (.inl rfl), key (.inr rfl)]) T fun p h => (isolated p h).1
  have small : ∑ p ∈ T, (if (p : ℝ) ≤ Q ^ e then Q ^ e else 0) ≤ Q ^ e * Q ^ e := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; gcongr
    refine le_trans (Nat.cast_le.2 ((Finset.card_le_card_of_injOn (t := .Icc 1 ⌊Q ^ e⌋₊) (fun q : Nat.Primes => q.1)
      (fun q h => Finset.mem_Icc.2 ⟨q.2.pos, Nat.le_floor (Finset.mem_filter.1 h).2⟩) fun _ _ _ _ => Subtype.ext).trans (by simp))) (Nat.floor_le (by positivity))
  have total := add_le_add (mul_le_mul_of_nonneg_left (most.trans ((pow_add ..).ge.trans ((X (by omega)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n := e) one))))) N.cast_nonneg) small
  rw [Finset.mul_sum, ← Finset.sum_add_distrib] at total
  refine le_trans (Finset.sum_le_sum fun q mem => ?_) (total.trans ?_)
  swap
  · calc _ = (N + 1) * Q ^ (2 * e) := by ring
      _ ≤ Q ^ N * Q ^ (2 * e) := by gcongr; exact le_trans (by exact_mod_cast N.lt_two_pow_self) (pow_le_pow_left₀ two_pos.le two N)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one (by omega)
  split_ifs with large
  · exact le_add_of_nonneg_of_le (by positivity) ((log_le_self (by simp)).trans large)
  obtain ⟨good, z, ⟨r, r0, conj⟩, legs, u, E, turns, afford, few, others⟩ := isolated q mem
  rw [add_zero, mul_left_comm]
  refine le_mul_of_one_le_right (by positivity) (likely q good conj _ fun v H value => leans.not_ge ?_)
  have pos : Z.pos (P.θ (q, v) ^ r) = r * log q := by simp
  have pos' : Z.pos z = Z.pos (P.θ (q, v) ^ r) := by obtain ⟨y, rfl⟩ := isConj_iff.1 conj; simp [Z.pos_mul, P.pos_cls]
  have far : Q ^ e ≤ exp (Z.pos (P.θ (q, v) ^ r)) := (not_le.1 large).le.trans ((le_exp_log _).trans
    (exp_le_exp.2 (pos ▸ le_mul_of_one_le_left (by positivity) (by exact_mod_cast r0))))
  replace H := H r r0
  rw [← pos] at H
  rw [pos'] at legs few others
  rw [← value] at turns
  generalize P.θ (q, v) ^ r = θ at H legs few others turns far
  have high : log Q ≤ Z.pos θ := (log_le_iff_le_exp p).2 (l₂.trans ((pow_one Q₂).ge.trans ((X (by omega)).trans far)))
  have θ0 : 0 ≤ Z.pos θ := by linarith [B.one_le_log]
  have mem : (Q ^ C₀)⁻¹ ∈ Ioc 0 (Q ^ C₀)⁻¹ := ⟨by positivity, le_rfl⟩
  refine (lean M (h := (Q ^ C₀)⁻¹) ⟨B₂, ⟨.univ, by simp, ?_⟩, ⟨mem.1, inv_le_one_of_one_le₀ (one_le_pow₀ one)⟩, mass,
    probe _ two (tolerance_le_half c.two_le) ⟨B.ℓ, c.ℓ_le⟩ mem, R1, cost⟩ hb ((Nat.pow_le_pow_right (by omega) (by omega)).trans level)
    (le_trans (by gcongr; omega) legs) ((pow_add ..).ge.trans ((X (by omega)).trans far)) ξ few cap.1 (ok k (.inl rfl)).1 (ok k (.inl rfl)).2.1
    (ok k' (.inr rfl)).2.1 turns (fun M' norm => ?_) (fun j h => ⟨x j, which j, marks j (ne h), others j (ne h)⟩) H).trans ?_
  · calc _ ≤ Q⁻¹ ^ 2 * Q⁻¹ * (Q * Q) := mul_le_mul thin (by simpa using B.J.trans (le_mul_of_one_le_left p.le one)) (by simp) (by positivity)
      _ = Q⁻¹ := by field_simp
      _ ≤ _ := δ
  · refine (isBoundedTestFunction_comp M' n2 two ?_ (le_trans ?_ legs) (afford.imp id (.imp id (·.of_le (pow_le_pow_right₀ one (by omega)))))).truncatedHeightBoundPrice_cellFlag
      ((S.cellIn_test M' _).mono fun _ => And.right) norm ⟨by linarith [hw.1], hw.2⟩ mem ⟨B.ℓ, c.ℓ_le_half⟩ (one_le_pow₀ (by linarith))
    · exact (div_le_div_of_nonneg_right (by linarith [turns.entropy, k'.zero_le_cap, (ok k (.inl rfl)).1]) (by positivity)).trans
        (le_mul_of_one_le_left (div_nonneg cap.1.le (by positivity)) one)
    · rw [abs_of_nonneg (add_nonneg ξ θ0)]
      calc _ ≤ C₀ * S.a * (Z.pos θ + Z.pos θ) := by gcongr; linarith [(abs_le.1 (B.abs_le i)).2]
        _ = (2 * C₀ : ℕ) * S.a * Z.pos θ := by push_cast; ring
        _ ≤ _ := by gcongr; omega
  · calc _ ≤ (C₂ : ℝ) / c.b + C₁ * (6 / c.b) := by gcongr; exact c.passes_error i
      _ = (C₂ + 6 * C₁ : ℕ) / c.b := by push_cast; ring
      _ ≤ _ := by gcongr; omega

theorem proposition74 : ∀ᶠ C in atTop, ∀ M, Proposition74 P.toLocal S.f S.a (S.strength M) C := by
  obtain ⟨A, H⟩ := S.sum_log_le
  filter_upwards [eventually_ge_atTop (9 * A + 100)] with C large M b hb s hs k l n Q chain strong Cb level bQ sQ eQ _ afford T isolated
  have B := Comb.regular_bounded_pow hb hs bQ sQ eQ
  have b0 : (0 : ℝ) < b := by positivity
  have one : 1 ≤ Q := le_trans (by exact_mod_cast b0) bQ
  obtain rfl | ⟨p₀, m₀⟩ := T.eq_empty_or_nonempty; · simp; positivity
  have long : (Q ^ 9) ^ A ≤ Q ^ C := by rw [← pow_mul]; exact pow_le_pow_right₀ one (by omega)
  have l₉ : Q ≤ Q ^ 9 := le_self_pow₀ one (by simp)
  have caps (j) (h : j ≤ l) : (k j).cap ≤ (k 0).cap := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨-, z, -, -, a⟩ := isolated p₀ m₀
      obtain ⟨u, a, -⟩ := a j h
      linarith [a.entropy, ih (by omega), show 0 ≤ u.entropy from log_natCast_nonneg _]
  let c := Comb.regular hb hs
  let m (j) := S.mark (M n) (k j) (k 0).bits
  obtain ⟨j, lt, i, t, leans⟩ : ∃ j < l, ∃ i t, (A : ℝ) / b < c.lean c.w (c.marking (c.interpolatedMark Fin.revPerm (m j) (m (j + 1)) i) t) i (m j) -
      c.lean c.w (c.marking (c.interpolatedMark Fin.revPerm (m j) (m (j + 1)) i) t) i (m (j + 1)) := by
    by_contra! h
    have a := Finset.sum_le_sum fun j (x : j ∈ Finset.range l) => c.strength_sub_le _ _ _ le_rfl (h j (Finset.mem_range.1 x))
    have z := c.strength_sub_le 1 (m l) c.free le_rfl (κ := 0) fun i t => by
      rw [Comb.lean_const (by simp) (a := 0) (S.mark_eq_zero _ chain.last), Comb.lean_const (by simp) (x := c.free) rfl, sub_self]
    rw [Finset.sum_range_sub' fun j => c.strength (m j), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
    have l1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.pos_of_ne_zero fun e => chain.pos.ne' (e ▸ chain.last)
    have d : c.b ^ 2 * toleranceBound c.b ≤ ((b : ℝ) ^ 1)⁻¹ := c.pow_mul_tol_le (by simp)
    have e : 2 * (A : ℝ) + 16 < C := by exact_mod_cast (by omega : 2 * A + 16 < C)
    change _ ≤ c.strength (m 0) at strong
    rw [Comb.strength_free] at z
    refine lt_irrefl (0 : ℝ) ?_
    linear_combination strong + a + z + 8 * d + 8 * mul_le_mul_of_nonneg_left d l.cast_nonneg + 8 * div_le_div_of_nonneg_right l1 b0.le +
      mul_lt_mul_of_pos_right e (by positivity : (0 : ℝ) < l / b)
  refine (H (c := c) (κ := (k 0).cap) (M n) (fun i' => if i < i' then k j else k (j + 1)) B (show 100 ≤ b by omega)
    ((Nat.pow_le_pow_right (show 0 < b by omega) (by omega)).trans level) (mul_nonneg (Nat.cast_nonneg _) hs.le) ⟨chain.pos, chain.le⟩ (by simp)
    (fun _ => ite_eq_or_eq ..) (fun i' n => ?_) ?_ leans fun p mem => ?_).trans long
  · simp only [Comb.interpolatedMark, n, ↓reduceIte, Fin.revPerm_apply, Fin.rev_lt_rev]; split <;> rfl
  · have key (j) (h : j ≤ l) : (k j).cap ≤ (k 0).cap ∧ (k j).Tame n ∧ (S.a = 0 ∨ n ≤ Q ^ 9 ∨ (k j).IsLong n ((Q ^ 9) ^ A)) :=
      ⟨caps j h, chain.tame j h, afford.imp id (.imp (·.trans l₉) fun a => h.eq_or_lt.elim (fun e => .inl (e ▸ chain.last))
        fun h => (a j h).of_le (by positivity) long)⟩
    rintro _ (rfl | rfl)
    exacts [key j lt.le, key _ lt]
  obtain ⟨good, z, power, legs, a⟩ := isolated p mem
  obtain ⟨u, iso, a⟩ := a j lt
  obtain ⟨E, few, before, after⟩ := iso.others
  have z0 : 0 ≤ Z.pos z := by
    obtain ⟨r, -, conj⟩ := power
    obtain ⟨y, rfl⟩ := isConj_iff.1 conj
    simp [Z.pos_mul, P.pos_cls]; positivity
  have s1 := lt_min hs one_pos
  refine ⟨good, z, power, le_trans (by gcongr; omega) legs, u, E, ⟨(Nat.succ_le_of_lt lt).eq_or_lt.imp (fun e => (congrArg (fun j => (k j).cap) e).trans chain.last)
    fun h => chain.full _ ⟨by simp, h⟩, chain.determines j lt, iso.entropy, iso.small, iso.audible, iso.silent⟩,
    a.imp id (.imp (·.trans l₉) (·.of_le long)), few.imp (fun h _ => ?_) id, fun i' n q loud near => ?_⟩
  · change 2 * b / min s 1 * _ ≤ (b : ℝ)⁻¹
    calc _ ≤ b * b / min s 1 * (toleranceBound b * min s 1) := by gcongr; exact_mod_cast hb
      _ = b ^ 2 * toleranceBound b := by field_simp
      _ ≤ ((b : ℝ) ^ 1)⁻¹ := c.pow_mul_tol_le (by simp)
      _ = _ := by simp
  have ℓ : toleranceBound b * min s 1 ≤ s / 2 := by nlinarith [tolerance_le_half hb, min_le_left s 1]
  obtain ⟨x, y⟩ := abs_le.1 (show |log q - (Z.pos z + (i : ℕ) * s - (i' : ℕ) * s)| ≤ s / 2 from near.trans ℓ)
  have gap {i i' : ℕ} (h : i < i') (k : i' < b ^ 8) : s ≤ i' * s - i * s ∧ i' * s - i * s + s ≤ b ^ 8 * s := by
    have h : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    have k : (i' : ℝ) + 1 ≤ b ^ 8 + i := by exact_mod_cast k.trans_le (Nat.le_add_right ..)
    constructor <;> linarith [mul_le_mul_of_nonneg_right h hs.le, mul_le_mul_of_nonneg_right k hs.le]
  split_ifs at loud with h
  · obtain ⟨_, _⟩ := gap (Fin.lt_def.1 h) i'.2
    exact before q loud ⟨by linarith, by linarith⟩
  · obtain ⟨_, _⟩ := gap (Fin.lt_def.1 ((not_lt.1 h).lt_of_ne n)) i.2
    exact after q loud ⟨by linarith, by linarith⟩

end Scene
end FiniteCoverTheory.Isolation

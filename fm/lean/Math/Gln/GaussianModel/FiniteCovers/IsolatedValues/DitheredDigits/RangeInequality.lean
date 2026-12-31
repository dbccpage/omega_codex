import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.ProbePairing
import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.RoundedPairings

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Set Real Filter Blocks
open scoped BigOperators

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (S : Scene P)

omit [Linear Z] in
theorem given_slide {n r₁ r₂ n' n'' : ℕ} {Q Q' : ℝ} {B : Blocks n} (R : B.IsRange Q Q' r₁ r₂ n' n'') (i : Fin S.D) (u v) :
    given id (slide B r₁ r₂ i u v).var = n'' - n' := by
  have h := (B.isChart S.D).adapted (slide B r₁ r₂ i u v).adapted
  obtain ⟨F⟩ := h.nonempty_flags (G := S.G) Classical.ofNonempty
  rw [Slide.var, F.given_id h, sum_hidden R.lt.le R.top, R.low, R.high, Nat.add_sub_add_left, Nat.cast_sub R.le.1]

theorem normal_neg {Ω α : Type} [Fintype Ω] (M : Model S.G Ω) {w : Ω → α} {U Q : ℝ} (u : 0 < U) (q : 0 ≤ Q) (h : given id w ≤ U * Q ^ 2) :
    ((√U)⁻¹ • M.neg w).In P.ConstW ∧ ((√U)⁻¹ • M.neg w).mean = 0 ∧ ‖(√U)⁻¹ • M.neg w‖ ≤ Q :=
  ⟨(S.constW_neg M w).smul isLat_constW _, by rw [Flag.mean_smul _ (by positivity)]; simp, by
    rwa [Flag.norm_smul _ (by positivity), inv_mul_le_iff₀ (by positivity), M.norm_neg, sqrt_le_left (by positivity), mul_pow, sq_sqrt u.le]⟩

set_option maxHeartbeats 500000 in
theorem eventually_fall (C : ℕ) : ∀ᶠ K : ℕ in atTop, ∀ ⦃c : Comb⦄ ⦃k : ReadingData⦄ ⦃n n' n'' r₁ r₂ Λ K' : ℕ⦄ ⦃B : Blocks n⦄ ⦃M : Model S.G (B.State S.D)⦄
    (F : Flags M (B.member S.D)) ⦃Q Q' δ ε : ℝ⦄ ⦃T : Set ℝ⦄ ⦃τ : Z → L.SubspaceFlag⦄ ⦃i : Fin S.D⦄, 1 < Λ → 100 ≤ c.b → c.Bounded Q → K ≤ Q → K ≤ Q' → Q ^ K ≤ 2 ^ n →
    0 < k.cap → k.Tame n → n'' ≤ Q * k.cap → B.IsRange Q Q' r₁ r₂ n' n'' → FewDeviatingPrimes P.toLocal S.f k (δ * k.cap) T Q K' → K ≤ K' → 0 ≤ ε →
    (∀ j ∈ Icc 2 K, (S.mark (M.restrict .fst) k k.bits).IsStepwiseBoundedMark C (Q ^ j)) → (∀ y, (τ y).In P.ConstW ∧ (τ y).mean = 0 ∧ ‖τ y‖ ≤ Q) →
    (∀ j ∈ Icc 2 K, ∀ ξ, |ξ| ≤ K * log Q → IsBoundedTestFunction P C (Q ^ j) ξ fun z => τ (S.round n z)) →
    (∀ y, Along i Q (Q ^ K) (S.dir y) → ∃ u : ℤ → ℝ, (∀ a, u a ∈ T ∧ |u a| ≤ 2 ^ (n + 2)) ∧ (slide B r₁ r₂ i u (S.dir y)).Accurate (Q ^ 10)⁻¹ ∧
      ∃ γ ∈ Aut.on (L := L) P.sitesᶜ, (∀ z, γ • (S.mark (M.restrict .fst) k k.bits).y z = (S.mark (M.restrict .fst) k k.bits).y z) ∧
        d2 ((√k.bits)⁻¹ • M.neg (slide B r₁ r₂ i u (S.dir y)).var) (γ • τ y) ≤ ε) →
    ∀ᶠ y in P.c.generic, fall S (M.restrict .fst) c k F Λ (B.hidden r₁ r₂ i) y ≤ √k.bits * (2 * (100 * (√δ + Q⁻¹ + Q'⁻¹)) + 4 * c.b * ε + K / Q) := by
  filter_upwards [eventually_falls S C, eventually_ge_atTop (10 * S.D + 16)]
    with K falls big c k n n' n'' r₁ r₂ Λ K' B M F Q Q' δ ε T τ i Λ1 hb bounded KQ KQ' level cap tame short R quiet KK ε0 cheap hτ priced tests
  have U := cap.trans_le (cap_le_bits cap)
  have s0 : 0 ≤ (√k.bits)⁻¹ := by positivity
  have q : 3 ≤ Q := le_trans (by norm_cast; omega) KQ
  have q1 : 1 ≤ Q := by linarith
  have q' : 1 ≤ Q' := le_trans (by norm_cast; omega) KQ'
  obtain ⟨l1, Kn⟩ := mul_log_le q level
  have Kn := Nat.cast_le.1 ((le_mul_of_one_le_right K.cast_nonneg l1).trans Kn)
  have cst (x) : ((√k.bits)⁻¹ • F.q x).In P.ConstW := (constW_q S F x).smul isLat_constW _
  have add (u v) : F.q (weights B S.D Λ) + M.neg (slide B r₁ r₂ i u v).var = _ := F.add_neg (B.isChart S.D) (slide B r₁ r₂ i u v).adapted Λ1 (B.hidden r₁ r₂ i)
  have bars := norm_bar_mark S (M.restrict .fst) cap hb
  refine (falls (δ := 100 * (√δ + Q⁻¹ + Q'⁻¹)) (i := i) bounded KQ level cheap bars (cst (weights B S.D Λ))
    (cst (weights B S.D Λ - (B.hidden r₁ r₂ i : Set (B.Index S.D)).indicator 1)) ?_ hτ priced
    (fun x m => quiet x ⟨m.1, m.2.trans (pow_le_pow_right₀ q1 KK)⟩) (by positivity) ε0 fun y along => ?_).mono fun y h => ?_
  · have := d2_add_le 0 (M.neg (slide B r₁ r₂ i 0 0).var) (F.q (weights B S.D Λ))
    rw [zero_add, add_comm, add, d2_comm 0, d2_zero, M.norm_neg, le_sqrt (by simp) (given_nonneg ..), given_slide S R] at this
    rw [Flag.d2_smul _ _ s0, mul_pow, inv_pow, sq_sqrt U.le, inv_mul_le_iff₀ U]
    nlinarith only [this, short, cap_le_bits cap, q1, n'.cast_nonneg (α := ℝ)]
  · obtain ⟨u, mem, accurate, γ, o, fix, d⟩ := tests y along
    refine ⟨γ, o, fix, _, by rw [← Flag.smul_add _ _ s0, add], d, fun p good loud θ conj z cross => ?_⟩
    have g := (R.decodes (le_trans (by norm_cast; omega) KQ) (le_trans (by norm_cast; omega) KQ') accurate).given_le (by positivity) uniform_fst
      (fun _ => mem _) (by omega) tame cross (η := δ * k.cap) (by_contra fun h => loud ⟨good, θ, conj, h⟩)
    have e : (S.mark (M.restrict .fst) k k.bits).y z = (√k.bits)⁻¹ • M.flag fun x => k.var (S.form (S.round n z)) x.1 := 
      congrArg ((√k.bits)⁻¹ • ·) (M.flag_restrict .fst _)
    rw [pair_smul_left _ _ s0, le_inv_mul_iff₀ (by positivity), e]
    refine le_trans ?_ (le_pair_neg M _ _ (e ▸ bars z))
    have : (2 : ℝ) ^ (-(n / 8 : ℝ)) ≤ (Q ^ 2)⁻¹ := by
      rw [rpow_neg zero_le_two]; gcongr
      refine le_of_pow_le_pow_left₀ (n := 8) (by omega) (by positivity) ?_
      rw [← pow_mul, ← rpow_mul_natCast zero_le_two]; simpa using (pow_le_pow_right₀ q1 (by omega)).trans level
    have g := sqrt_le_iff.2 ⟨show 0 ≤ √k.bits * (50 * (√δ + Q⁻¹ + Q'⁻¹)) by positivity, g.trans <| calc
      _ ≤ Q * k.cap / Q ^ 3 + 1002 * (√δ ^ 2 * k.cap) + 1000 * k.cap * ((Q ^ 2)⁻¹ + (Q' ^ 2)⁻¹ + (Q ^ 2)⁻¹) := by
        gcongr ?_ / _ + _ * (?_ * _) + _ * ((Q ^ ?_)⁻¹ + (Q' ^ ?_)⁻¹ + ?_) <;> simp [sq_sqrt']
      _ = k.cap * (1002 * √δ ^ 2 + 2001 * Q⁻¹ ^ 2 + 1000 * Q'⁻¹ ^ 2) := by field_simp; ring
      _ ≤ _ := by
        rw [mul_pow, sq_sqrt U.le]; refine mul_le_mul (cap_le_bits cap) ?_ (by positivity) U.le
        rw [← sub_nonneg]; ring_nf; positivity⟩
    linarith only [g]
  · simp only [pair_smul_right _ _ s0, ← mul_sub, ← Finset.mul_expect] at h
    exact (inv_mul_le_iff₀ (by positivity)).1 h

theorem exists_slides : ∃ K : ℕ, ∀ C ≥ K, ∀ ⦃c : Comb⦄ ⦃k : ReadingData⦄ ⦃n n' n'' r₁ r₂ : ℕ⦄ ⦃B : Blocks n⦄ (M : Model S.G (Box S.D n)) ⦃Q Q' δ : ℝ⦄ ⦃T : Set ℝ⦄,
    100 ≤ c.b → c.Bounded Q → C ≤ Q → C ≤ Q' → Q ^ C ≤ 2 ^ n' → k.cap ∈ Ioc 0 (n : ℝ) → k.Tame n → n'' ≤ Q * k.cap → B.IsRange Q Q' r₁ r₂ n' n'' →
    (S.a = 0 ∨ n ≤ Q) → IsRangeCovering T n' n'' → FewDeviatingPrimes P.toLocal S.f k (δ * k.cap) T Q C → Slides S M c k B r₁ r₂ (K * (√δ + Q⁻¹ + Q'⁻¹)) := by
  obtain ⟨C₀, marks, tests⟩ := (S.representation_mark_bound.and S.isBoundedTestFunction_comp_round).exists
  obtain ⟨K, falls⟩ := (eventually_fall S C₀).exists
  refine ⟨2 * K + 200, ?_⟩
  rintro C big c k n n' n'' r₁ r₂ B _ Q Q' δ T hb bounded CQ CQ' level cap tame short R low sweep quiet M F Λ i rfl Λ1
  have q : 4 ≤ Q := le_trans (by norm_cast; omega) CQ
  have q' : 4 ≤ Q' := le_trans (by norm_cast; omega) CQ'
  have q1 : 1 ≤ Q := by linarith
  have level' := level.trans (pow_le_pow_right₀ one_le_two (R.le.1.trans R.le.2))
  obtain ⟨l1, Cn⟩ := mul_log_le (by linarith) level'
  have Cn := Nat.cast_le.1 ((le_mul_of_one_le_right C.cast_nonneg l1).trans Cn)
  have fine : (2 ^ (n' / 2 : ℝ) * Q ^ K + 1) * Q ^ 11 ≤ 2 ^ n' := by
    have e : ((2 : ℝ) ^ (n' / 2 : ℝ)) ^ 2 = 2 ^ n' := by rw [← rpow_mul_natCast zero_le_two]; simp
    have a : Q ^ (K + 12) ≤ 2 ^ (n' / 2 : ℝ) := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [e, ← pow_mul]; exact (pow_le_pow_right₀ q1 (by omega)).trans level)
    have b : 1 ≤ 2 ^ (n' / 2 : ℝ) * Q ^ K := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ q1).trans a) (one_le_pow₀ q1)
    calc _ ≤ 2 ^ (n' / 2 : ℝ) * Q ^ K * Q * Q ^ 11 := by gcongr ?_ * _; nlinarith only [b, q]
      _ = 2 ^ (n' / 2 : ℝ) * Q ^ (K + 12) := by ring
      _ ≤ _ := by rw [← e, sq]; gcongr
  choose! u mem accurate using fun y (h : Along i Q (Q ^ K) (S.dir y)) => R.exists_slide q h sweep fine
  have self {j} (m : j ∈ Icc 2 K) : Q ≤ Q ^ j := le_self_pow₀ q1 (by have := m.1; omega)
  have U := cap.1.trans_le (cap_le_bits cap.1)
  filter_upwards [falls F (τ := fun y => (√k.bits)⁻¹ • M.neg (slide B r₁ r₂ i (u y) (S.dir y)).var) Λ1 hb bounded (le_trans (by norm_cast; omega) CQ)
    (le_trans (by norm_cast; omega) CQ') ((pow_le_pow_right₀ q1 (by omega)).trans level') cap.1 tame short R quiet (by omega) le_rfl
    (fun j m => marks _ (by omega) (by linarith [self m]) le_rfl cap.2 tame (low.imp_right fun h => .inl (h.trans (self m))))
    (fun y => normal_neg S M U (by linarith) (by
      rw [given_slide S R, mul_comm]
      exact (sub_le_self _ n'.cast_nonneg).trans (short.trans (mul_le_mul (le_self_pow₀ q1 two_ne_zero) (cap_le_bits cap.1) cap.1.le (by positivity)))))
    (fun j m ξ _ => tests (fun y => (√k.bits)⁻¹ • M.neg (slide B r₁ r₂ i (u y) (S.dir y)).var) ξ (fun _ => (S.constW_neg M _).smul isLat_constW _)
      (by linarith [self m]) (low.imp_right (self m).trans'))
    fun y h => ⟨u y, mem y h, accurate y h, 1, one_mem _, by simp, by simp⟩] with y h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  rw [← sub_nonneg]; push_cast; ring_nf; positivity

end FiniteCoverTheory.Isolation.Dither

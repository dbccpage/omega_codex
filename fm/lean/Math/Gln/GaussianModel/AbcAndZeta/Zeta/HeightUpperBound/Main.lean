import Gln.GaussianModel.AbcAndZeta.Zeta.ExplicitFormula.StepApproximation
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.ShortIntervals
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.ChoiceOfParameters
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Integers
later_mathlib

open Filter NumberField ModP DigitProfile FiltrationCone Set Real
open scoped NNReal

namespace HeightUpperBound

theorem mem_Ioc_pow_mul_iff {A B θ x : ℝ} (nonneg : 0 ≤ A) (one_le : 1 ≤ θ) (le : θ * A ≤ B)
    (T : ℕ) : x ∈ Ioc A (θ ^ T * B) ↔ ∃ i < T + 1, x ∈ Ioc (θ ^ i * A) (θ ^ i * B) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have left : A ≤ θ ^ (T + 1) * A := le_mul_of_one_le_left nonneg (one_le_pow₀ one_le)
    have overlap : θ ^ (T + 1) * A ≤ θ ^ T * B := by grw [pow_succ, mul_assoc, le]
    have right : θ ^ T * B ≤ θ ^ (T + 1) * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le T.le_succ) (le.trans' (by positivity))
    rw [Nat.exists_lt_succ_right, ← ih]
    grind

theorem lt_windowCount_pow_mul_iff {a q θ μ : ℝ} {h j : ℕ} (pos : 0 < a) (one_le : 1 ≤ θ)
    (le : 9 / 8 * θ ≤ q) (hh : 1 < h) (T : ℕ) :
    j < windowCount (θ ^ T * q) a h μ ↔ ∃ i < T + 1, j < windowCount q (θ ^ i * a) h μ := by
  have hq : 9 / 8 ≤ q := by linarith
  let A := a + a / 8 * (j / (h - 1 : ℕ))
  let B := q * (9 / 8 * a - a / 8 * (j / (h - 1 : ℕ)))
  have long : j < windowCount (θ ^ T * q) a h μ ↔ j < h ∧ μ ∈ Ioc A (θ ^ T * B) := by
    rw [lt_windowCount_iff pos hh.ne' (by grw [← one_le_pow₀ one_le, one_mul, hq]), mul_assoc]
  have short (i : ℕ) :
      j < windowCount q (θ ^ i * a) h μ ↔ j < h ∧ μ ∈ Ioc (θ ^ i * A) (θ ^ i * B) := by
    rw [lt_windowCount_iff (by positivity) hh.ne' hq]
    simp only [A, B]
    ring_nf
  have overlap (lt : j < h) : θ * A ≤ B := by
    have A_le : A ≤ 9 / 8 * a := (windowLeftEnd_mem pos (Nat.le_sub_one_of_lt lt)).2
    calc θ * A ≤ q * a := by grw [A_le, ← mul_assoc, mul_comm θ, le]
      _ ≤ B := mul_le_mul_of_nonneg_left (by unfold A at A_le; linarith) (by linarith)
  by_cases lt : j < h
  · simpa only [long, short, lt, true_and] using
      mem_Ioc_pow_mul_iff (by positivity) one_le (overlap lt) T
  · simp [long, short, lt]

variable {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)

theorem exists_heightLEMainTerm_windowStack {q : ℝ} (hq : 2 ≤ q) :
    ∃ (e : ℕ) (C : ℝ≥0), ∀ S : HeightBoundParameters L, C ≤ S.Q →
    ∀ {h : ℕ} {a : ℝ}, 1 < h → 16 * h ≤ S.n → 4 * S.leastWeight ≤ a → q * a ≤ S.ϖ →
    ∀ {γ : Type} [Fintype γ] [Nonempty γ], 2 ^ S.n * (e * S.n + 1) ∣ Fintype.card γ →
      S.HeightLEMainTerm X C (fun _ : γ => windowStack q a h) (houseBall (S.cubeSide 2)) := by
  obtain ⟨e, C, on_integers⟩ := exists_heightLEMainTerm_houseBall X (A := 10 ^ 6)
  obtain ⟨T, lt⟩ := pow_unbounded_of_one_lt q (show (1 : ℝ) < 21 / 20 by norm_num)
  obtain ⟨θ, ⟨one_le, θ_le⟩, rfl⟩ : ∃ θ ∈ Icc 1 (21 / 20 : ℝ), θ ^ T * (32 / 27) = q :=
    intermediate_value_Icc (by norm_num) (by fun_prop) ⟨by simp; linarith, by linarith⟩
  refine ⟨e, 3 * ((T + 1 : ℕ) * C) + 1, fun S le_Q h a hh hn ha le γ _ _ ⟨K, card_eq⟩ => ?_⟩
  replace le_Q : C ≤ S.Q := le_trans (by rify; nlinarith [C.coe_nonneg]) le_Q
  let β := Fin (2 ^ S.n * K)
  let ι : β × Fin (e * S.n + 1) ≃ γ := Fintype.equivOfCardEq (by simp [β, card_eq, mul_right_comm])
  have : Nonempty β := ‹Nonempty γ›.map (ι.symm · |>.1)
  let HasBound (C : ℝ≥0) (w : DigitProfile) (q : ℝ) :=
    S.HeightLEMainTerm X C (fun _ : β × Fin (e * S.n + 1) => w) (houseBall q)
  have short {b} (mem : b ∈ Icc (4 * S.leastWeight) S.ϖ) :
      HasBound C (windowStack (32 / 27) b h) (S.cubeSide 2 + S.cubeSide 2) := by
    have pos := S.pos_of_mem mem
    have rational (i k : ℕ) : S.HeightLEMainTerm X (10 ^ 6)
        (fun _ : β × Fin (i + 1) => (windowStack (32 / 27) b h).take k)
        (shortVectors (S.cubeSide 4) 1) :=
      S.heightLEMainTerm_take_windowStack X mem hh hn k ⟨K * (i + 1), by simp [β, mul_assoc]⟩
    lift b to ℝ≥0 using pos.le
    exact on_integers S le_Q ⟨pos, by rify; linarith [mem.2]⟩ (fun _ _ => by grind [ofCount_apply])
      ((isSupportedIn_windowStack pos hh).mono (by omega) le_rfl (by linarith)) rational
  have pos : 0 < a := by linarith [S.leastWeight_pos]
  have mem (i) (lt : i < T + 1) : θ ^ i * a ∈ Icc (4 * S.leastWeight) S.ϖ := by
    refine ⟨ha.trans (le_mul_of_one_le_left pos.le (one_le_pow₀ one_le)), le.trans' ?_⟩
    grw [Nat.le_of_lt_succ lt, ← show (1 : ℝ) ≤ 32 / 27 by norm_num, mul_one]
  have union {j μ} : j < windowCount (θ ^ T * (32 / 27)) a h μ ↔
      ∃ i < T + 1, j < windowCount (32 / 27) (θ ^ i * a) h μ :=
    lt_windowCount_pow_mul_iff pos one_le (by linarith) hh T
  have long : HasBound (3 * ((T + 1 : ℕ) * C) + 1) (windowStack (θ ^ T * (32 / 27)) a h)
      (S.cubeSide 2) :=
    S.heightLEMainTerm_of_cover (fun i lt => short (mem i lt))
      (indicator := fun _ _ _ => by grind [ofCount_apply])
      (inside := fun i lt _ j μ => by simpa [ofCount_apply] using mt (union.2 ⟨i, lt, ·⟩))
      (cover := fun _ j μ => by simpa [ofCount_apply, apply_ite] using union.1)
  exact long.of_comp ι.toEmbedding (eq := fun _ => rfl) (off := by simp)
    (maps := fun _ small k => small (ι k))

variable [Fact (IsSquare (-1 : L))]

theorem exists_nearHeightLEOn_windowStack {q : ℝ} (hq : 2 ≤ q) : ∃ C ≥ (0 : ℝ), ∀ᶠ y : ℝ in atTop,
    ∀ n : ℕ, exp y ≤ n → ∃ m > 0, ∀ (γ : Type) [Fintype γ] [Nonempty γ], m ∣
      Fintype.card γ → ∀ a ≥ (1 : ℝ),
      letI w := windowStack q a n
      NearHeightLEOn X (n ^ 2 / (exp (y / 64) * (y * n) ^ 2) * √(Fintype.card γ * (y * n)))
        (houseBall (exp (y * n))) (fun _ : γ => w)
        (Fintype.card γ * (y * n * lebesgueWeight w + C * (a * n ^ 2 * log y))) := by
  obtain ⟨e, C, on_integers⟩ := exists_heightLEMainTerm_windowStack X hq
  lift q to ℝ≥0 using by positivity
  refine ⟨C * (3 * q * (16 ^ 2 * 4)), by positivity, ?_⟩
  filter_upwards [eventually_exists_heightBoundParameters L, eventually_ge_atTop (C : ℝ),
    eventually_ge_atTop (12 * q : ℝ)] with y scales C_le q_le n le_n
  have y_pos : 0 < y := by linarith
  have one_lt : 1 < n := mod_cast (one_lt_exp_iff.2 y_pos).trans_le le_n
  refine ⟨2 ^ (16 * n) * (e * (16 * n) + 1), by positivity, fun γ _ _ dvd a ha => ?_⟩
  lift a to ℝ≥0 using by positivity
  obtain ⟨S, ϖ_eq : S.ϖ = q * a, n_eq : S.n = 16 * n, ⟨le_Q : y ≤ S.Q, Q_le : ↑S.Q ≤ y ^ 4⟩,
      weight_le : y * S.leastWeight ≤ S.upperEnd, price_le : S.heightPerWeight ≤ y * n,
      size_le : exp (y * n) ≤ S.Q ^ (S.R + 2 * S.n),
      errors : 4 * S.δ ≤ 1 / (y ^ 5 * exp (y / 64))⟩ :=
    scales n le_n (q * a) (mul_pos (two_pos.trans_le hq) (one_pos.trans_le ha))
  have end_eq : (S.upperEnd : ℝ) = 3 * q * a := by simp [ϖ_eq, mul_assoc]
  have le_a : 4 * S.leastWeight ≤ a :=
    le_of_mul_le_mul_left (by nlinarith [a.coe_nonneg]) y_pos
  set w := windowStack q a n
  have bound : S.HeightLEMainTerm X C (fun _ : γ => w) (houseBall (S.cubeSide 2)) :=
    on_integers S (mod_cast C_le.trans le_Q) one_lt n_eq.ge le_a (by simp [ϖ_eq]) (n_eq ▸ dvd)
  set N := Fintype.card γ
  have δ_pos := S.δ_pos
  have distance := calc C * S.errorUnit γ
    _ = C * (S.δ * √(N * (S.n * S.Q))) := rfl
    _ ≤ y * (S.δ * √(N * (S.n * (y ^ 4 * y)))) := by
        gcongr
        exact Q_le.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    _ = y ^ 3 * (4 * S.δ) * √(N * (y * n)) := by
        rw [show N * (S.n * (y ^ 4 * y)) = (4 * y ^ 2) ^ 2 * (N * (y * n)) by push_cast [n_eq]; ring,
          sqrt_mul (by positivity), sqrt_sq (by positivity)]
        ring
    _ ≤ y ^ 3 * (1 / (y ^ 5 * exp (y / 64))) * √(N * (y * n)) := by gcongr
    _ = n ^ 2 / (exp (y / 64) * (y * n) ^ 2) * √(N * (y * n)) := by field
  have nonneg : 0 ≤ lebesgueWeight w := by unfold lebesgueWeight; positivity
  have main_eq : S.heightMainTerm (fun _ : γ => w) =
      S.heightPerWeight * (N * lebesgueWeight w) := by
    simp [HeightBoundParameters.heightMainTerm, HeightBoundParameters.heightPerWeight, profileInner,
      S.logInner_linearProfile (bound.le_support (Classical.arbitrary γ)), N]
    ring
  have log_le : log S.Q ≤ 4 * log y := by simpa using log_le_log (by positivity) Q_le
  have height := calc S.heightMainTerm (fun _ : γ => w) + C * S.heightErrorTerm γ
    _ = S.heightPerWeight * (N * lebesgueWeight w) +
        C * (3 * q * a * (N * ((16 * n) ^ 2 * log S.Q))) := by
        rw [main_eq, HeightBoundParameters.heightErrorTerm, end_eq]
        simp [n_eq, N]
    _ ≤ y * n * (N * lebesgueWeight w) +
        C * (3 * q * a * (N * ((16 * n) ^ 2 * (4 * log y)))) := by gcongr
    _ = N * (y * n * lebesgueWeight w + C * (3 * q * (16 ^ 2 * 4)) * (a * n ^ 2 * log y)) := by ring
  exact bound.nearHeightLEOn.mono distance (houseBall_subset (mod_cast size_le)) height

end HeightUpperBound

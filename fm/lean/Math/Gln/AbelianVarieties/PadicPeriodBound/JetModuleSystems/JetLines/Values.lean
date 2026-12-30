import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.LocalEstimate
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.Mean


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Vb
open Cu FiniteVariables
theorem nums {t y a' b : ℝ} (t0 : 20 ≤ t) (y1 : 1 ≤ y) (a1 : 1 ≤ a') (ab : a' * (y ^ 2 * t ^ 3) ≤ b) : ∃ ν n l ν' : ℕ, b * y ≤ ν ∧ 2 * ν ≤ t⁻¹ ^ 2 * (n + 1) ∧
    (l + 1 : ℕ) * y ≤ a' * (y ^ 2 * t ^ 3) ∧ a' * y ≤ ν' ∧ 3 * ν' ≤ t⁻¹ ^ 2 * (l + 1) ∧ l ≤ n ∧ ν ≤ n ∧ ν' ≤ n ∧ 2 * n + l + 2 ≤ b * y * t ^ 3 := by
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ (by linarith)
  have t3 : 20 * t ^ 2 ≤ t ^ 3 := by rw [pow_succ' t 2]; gcongr
  have u1 : 1 ≤ a' * y := one_le_mul_of_one_le_of_one_le a1 y1
  have u2 : 1 ≤ a' * y * t ^ 2 := one_le_mul_of_one_le_of_one_le u1 t2
  have u3 : 20 * (a' * y * t ^ 2) ≤ a' * y * t ^ 3 := by nlinarith
  have u4 : a' * y * t ^ 3 ≤ b := le_trans (by nlinarith) ab
  have v1 : b ≤ b * y := le_mul_of_one_le_right (by linarith) y1
  have v2 : b * y ≤ b * y * t ^ 2 := le_mul_of_one_le_right (by linarith) t2
  have v3 : 20 * (b * y * t ^ 2) ≤ b * y * t ^ 3 := by nlinarith
  have ce : ∀ x : ℝ, 1 ≤ x → ∃ k : ℕ, x ≤ k ∧ k ≤ x + 1 := fun x h => ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩
  obtain ⟨ν, a₁, a₂⟩ := ce (b * y) (by linarith)
  obtain ⟨n, b₁, b₂⟩ := ce (4 * (b * y * t ^ 2)) (by linarith)
  obtain ⟨ν', c₁, c₂⟩ := ce (a' * y) u1
  obtain ⟨l, d₁, d₂⟩ := ce (6 * (a' * y * t ^ 2)) (by linarith)
  have u0 : a' * y ≤ a' * y * t ^ 2 := le_mul_of_one_le_right (by linarith) t2
  refine ⟨ν, n, l, ν', a₁, ?_, ?_, c₁, ?_, Nat.cast_le.1 (show (l : ℝ) ≤ n by linarith), Nat.cast_le.1 (show (ν : ℝ) ≤ n by linarith),
    Nat.cast_le.1 (show (ν' : ℝ) ≤ n by linarith), by linarith⟩
  · rw [inv_pow, le_inv_mul_iff₀ (by linarith)]; nlinarith
  · push_cast; exact (mul_le_mul_of_nonneg_right (show _ ≤ a' * y * t ^ 3 by linarith) (by linarith)).trans_eq (by ring)
  · rw [inv_pow, le_inv_mul_iff₀ (by linarith)]; nlinarith
theorem eventually_exists_sqrt_log_scales (K c : ℕ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ t : ℝ in atTop, ∃ (s : ℝ) (κ : ℕ), t = s ^ 2 ∧ K ≤ Real.log t ∧ Real.log t ^ (c + 1) ≤ κ ∧
    κ ≤ 2 * Real.log t ^ (c + 1) ∧ K * κ ^ 2 ≤ s ∧ Real.log t ≤ ε * s := by
  have h : ∀ (m : ℕ) (d : ℝ), 0 < d → ∀ᶠ t : ℝ in atTop, Real.log t ^ m ≤ d * √t := fun m d d0 => by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (m : ℝ) one_half_pos).bound d0, eventually_ge_atTop 0] with t a t0
    rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at a
    exact (le_abs_self _).trans a
  filter_upwards [h (2 * (c + 1)) (1 / (4 * K + 1)) (by positivity), h 1 ε e, Real.tendsto_log_atTop.eventually_ge_atTop (K + 1), eventually_ge_atTop 0]
    with t a₁ a₂ a₃ t0
  have K0 := K.cast_nonneg (α := ℝ)
  have p1 : 1 ≤ Real.log t ^ (c + 1) := one_le_pow₀ (by linarith)
  have k := (Nat.ceil_lt_add_one (zero_le_one.trans p1)).le.trans (show _ ≤ 2 * Real.log t ^ (c + 1) by linarith)
  refine ⟨√t, _, (Real.sq_sqrt t0).symm, by linarith, Nat.le_ceil _, k, ?_, by simpa using a₂⟩
  rw [one_div, le_inv_mul_iff₀ (by positivity), pow_mul'] at a₁
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) k 2) K0).trans ?_
  nlinarith [sq_nonneg (Real.log t ^ (c + 1))]
theorem fin_num {s κ D δ G e : ℝ} (κ1 : 1 ≤ κ) (s0 : 0 ≤ s) (h₁ : δ * κ ≤ s) (h₂ : G * κ ≤ s ^ 2) :
    G + 2 * (3 * (3 * s) * (3 * s) / κ + D * (3 * s) / κ * (3 * s) + 3 * (3 * s) * δ) + 12 * (3 * s) * e + e ^ 2 ≤ (18 * D + 127) * (s ^ 2 / κ) + 7 * κ * e ^ 2 := by
  have κ0 : 0 < κ := by linarith
  obtain ⟨σ, rfl⟩ : ∃ σ, s = σ * κ := ⟨s / κ, by field_simp⟩
  have a₁ := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right h₁ κ0) s0
  have a₂ : G ≤ σ ^ 2 * κ := le_of_mul_le_mul_right (by linarith) κ0
  rw [show 3 * (3 * (σ * κ)) * (3 * (σ * κ)) / κ = 27 * (σ ^ 2 * κ) by field_simp; ring, show D * (3 * (σ * κ)) / κ = D * (3 * σ) by field_simp,
    show (σ * κ) ^ 2 / κ = σ ^ 2 * κ by field_simp]
  nlinarith [mul_nonneg κ0.le (sq_nonneg (e - 3 * σ)), mul_le_mul_of_nonneg_right κ1 (sq_nonneg e)]
end Vb
set_option maxHeartbeats 1600000 in
open Vb Sh FiniteVariables in
theorem jetValues_of_oneLevelLaws (hT : BasicLawsStatement) (hK : OneLevelLawsStatement) (hZ : JetSumStatement) (hC : JetWindowStatement) (hD : LowPointNearlyNearest) (hH : HZeroStatement) : JetWindowLiftStatement := by
  intro A dg 𝒮
  obtain ⟨_, k⟩ := hK dg
  obtain ⟨C₁, h₁⟩ := lines_as_modules hZ hC 1 0
  obtain ⟨D, hD⟩ := hD dg
  obtain ⟨C₂, h₂⟩ := hH dg 1 𝒮
  refine ⟨C₂ + 6 * C₁ + 4 + (C₂ + 2) * (D + 1) * 3, fun c ε ε0 => ?_⟩
  obtain ⟨K, K₁, K₂, K₃, K₄⟩ : ∃ K : ℕ, 54 * D + 400 ≤ K ∧ 4 * C₁ + 6 ≤ K ∧ (C₂ + 2) * D ≤ K ∧ c ≤ K := ⟨54 * D + 400 + (4 * C₁ + 6) + (C₂ + 2) * D + c, by omega⟩
  filter_upwards [h₂ (C₂ + 2 * C₁ + 1 + 2 * (c + 1)) (ε / 4) (by positivity), eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_exists_sqrt_log_scales K c (show 0 < ε / 4 by positivity))] with L H0 L0 ⟨s, κ, ts, l₁, l₂, l₃, l₄, l₅⟩
  intro t a b β 𝓛 ht ta ab β₁ β₂ hI hc l I'
  rw [Function.comp, ← ht] at ts l₁ l₂ l₃ l₅
  have L0' : (0 : ℝ) < L := Nat.cast_pos.2 L0
  obtain ⟨K₅, K₆, K₇⟩ : (54 * D + 400 : ℝ) ≤ K ∧ (4 * C₁ + 6 : ℝ) ≤ K ∧ (c : ℝ) ≤ K := ⟨by exact_mod_cast K₁, by exact_mod_cast K₂, by exact_mod_cast K₄⟩
  have D0 := D.cast_nonneg (α := ℝ)
  have C0 := C₁.cast_nonneg (α := ℝ)
  have lκ : Real.log t ≤ κ := (le_self_pow₀ (by linarith) c.succ_ne_zero).trans l₂
  have κ1 : (400 : ℝ) ≤ κ := by linarith
  have κκ : (κ : ℝ) ≤ κ ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have Ks : (K : ℝ) * κ ≤ s ∧ (K : ℝ) ≤ s ∧ (κ : ℝ) ^ 2 ≤ s := ⟨(mul_le_mul_of_nonneg_left κκ K.cast_nonneg).trans l₄,
    (le_mul_of_one_le_right K.cast_nonneg (by linarith)).trans l₄, (le_mul_of_one_le_left (sq_nonneg _) (by linarith)).trans l₄⟩
  have st : s ≤ t := ts ▸ le_self_pow₀ (by linarith) two_ne_zero
  have t4 : 400 ≤ t := by linarith
  have t1 : 1 ≤ t := by linarith
  have t2 : 400 * t ≤ t ^ 2 := sq t ▸ mul_le_mul_of_nonneg_right t4 (by linarith)
  have pw : ∀ {i j : ℕ}, i ≤ j → t ^ i ≤ t ^ j := pow_le_pow_right₀ t1
  obtain ⟨x, hx⟩ : ∃ x, x = (L : ℝ) ^ (ε / 4) := ⟨_, rfl⟩
  have xp : ∀ (i : ℕ) {y : ℝ}, y = i * (ε / 4) → (L : ℝ) ^ y = x ^ i := fun i y e => by rw [e, hx, mul_comm, Real.rpow_mul_natCast L0'.le]
  have tx : ∀ {i : ℕ}, i ≤ K * κ ^ 2 → t ^ i ≤ x := fun {i} h => by
    rw [hx, Real.rpow_def_of_pos L0', ← ht, ← Real.exp_log (show 0 < t ^ i by positivity), Real.exp_le_exp, Real.log_pow]
    refine (mul_le_mul ((Nat.cast_le.2 h).trans (by push_cast; exact l₄)) l₅ (by linarith) (by linarith)).trans_eq (by rw [ts]; ring)
  have Kκ : K ≤ K * κ ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos (Nat.cast_pos.1 (show (0 : ℝ) < κ by linarith)) 2)
  have x4 : t ^ 4 ≤ x := tx (by omega)
  have x3 : 400 ≤ x := (t4.trans (le_self_pow₀ t1 four_ne_zero)).trans x4
  have px : ∀ {i j : ℕ}, i ≤ j → x ^ i ≤ x ^ j := pow_le_pow_right₀ (by linarith)
  rw [xp 8 (by ring)] at hc
  rw [xp 4 (by ring)]
  have b1 : 1 ≤ b := ((one_le_pow₀ t1).trans ta).trans ab
  have cd : (𝓛.card : ℝ) ≤ 2 * L := by
    exact_mod_cast (Finset.card_le_card_of_injOn (t := Finset.Icc 1 (2 * L)) (fun q : Nat.Primes => q.1) (fun q h => Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨q.2.pos, (hI q h).2⟩))
      Subtype.val_injective.injOn).trans_eq (by simp)
  have bx : ∀ {i : ℕ}, i ≤ 7 → b * x ^ i ≤ 𝓛.card ∧ 2 * (b * x ^ i) ≤ L := fun {i} h => by
    have p : 0 ≤ b * x ^ i := by positivity
    have : _ ≤ b * x ^ 8 := (mul_le_mul_of_nonneg_left x3 p).trans (by rw [mul_assoc, ← pow_succ]; exact mul_le_mul_of_nonneg_left (px (by omega)) (by linarith))
    constructor <;> linarith
  have bx1 : 2 * (b * x) ≤ L := pow_one x ▸ (bx (i := 1) (by omega)).2
  have xb : x ≤ b * x := le_mul_of_one_le_left (by linarith) b1
  have xL : x ≤ L := by linarith
  have L2 : 400 * (L : ℝ) ≤ L ^ 2 := sq (L : ℝ) ▸ mul_le_mul_of_nonneg_right (x3.trans xL) L0'.le
  have L4 : 400 ≤ L := by exact_mod_cast x3.trans xL
  have LL : 2 * L ≤ L ^ 2 := sq L ▸ Nat.mul_le_mul_right _ (by omega)
  have lβ : 0 ≤ Real.log β ∧ Real.log β ≤ x := ⟨Real.log_natCast_nonneg _, by
    refine (Real.log_le_log (y := L ^ c) (Nat.cast_pos.2 ((pow_pos L0 _).trans_le β₁)) (by exact_mod_cast β₂)).trans ?_
    rw [Real.log_pow, ← ht]; exact le_trans (sq t ▸ mul_le_mul_of_nonneg_right (by linarith) (by linarith)) ((pw (show 2 ≤ 4 by omega)).trans x4)⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' * ((t ^ (2 * C₁)) ^ 2 * t ^ 3) := ⟨a / _, (div_mul_cancel₀ _ (by positivity)).symm⟩
  have w₁ : t ^ (C₂ + 2 * C₁ + 1) ≤ a' := le_of_mul_le_mul_right (le_trans (by rw [← pow_mul, ← pow_add, ← pow_add]; exact pw (by omega)) ta) (by positivity)
  have w₀ : 2 ≤ t ^ (C₂ + 2 * C₁ + 1) := le_trans (by linarith) (le_self_pow₀ t1 (Nat.succ_ne_zero _))
  have w₂ : a' ≤ a' * ((t ^ (2 * C₁)) ^ 2 * t ^ 3) := le_mul_of_one_le_right (by linarith) (by rw [← pow_mul, ← pow_add]; exact one_le_pow₀ t1)
  have lg : (Real.log (a' * ((t ^ (2 * C₁)) ^ 2 * t ^ 3) / a') + 3) * κ ≤ s ^ 2 := by
    rw [mul_div_cancel_left₀ _ (by linarith), ← pow_mul, ← pow_add, Real.log_pow, ← ts]; push_cast
    exact (mul_le_mul_of_nonneg_right (show _ ≤ (K : ℝ) * κ by
      linarith [mul_le_mul_of_nonneg_left lκ C0, mul_le_mul_of_nonneg_right K₆ κ.cast_nonneg]) (by linarith)).trans (by linarith)
  obtain ⟨ν, n, m, ν', n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ := nums (by linarith) (one_le_pow₀ t1) (by linarith) ab
  generalize a' * ((t ^ (2 * C₁)) ^ 2 * t ^ 3) = a at *
  have nH : (2 * n + m + 2) * t ≤ b * x := (mul_le_mul_of_nonneg_right n₉ (by linarith)).trans (by
    rw [mul_assoc, mul_assoc, ← pow_succ, ← pow_add]; exact mul_le_mul_of_nonneg_left (tx (by omega)) (by linarith))
  have nL : n + m + 1 < L := by
    have : (2 * n + m + 2 : ℝ) ≤ L := by linarith [le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 * n + m + 2 by positivity) t1]
    have : 2 * n + m + 2 ≤ L := by exact_mod_cast this
    omega
  have xx : x ≤ b * x ^ 2 ∧ b * x ≤ b * x ^ 2 := 
    have := mul_le_mul_of_nonneg_left (le_self_pow₀ (show 1 ≤ x by linarith) two_ne_zero) (zero_le_one.trans b1); ⟨xb.trans this, this⟩
  obtain ⟨P, I₁, d₁, lo, -, f, f0, fs, fP⟩ := H0 t _ b β 1 𝓛 ht (pw (by omega)) (pw (Nat.le_add_right _ _)) (w₁.trans (w₂.trans ab)) le_rfl β₁
    (fun q h => ⟨(hI q h).1, (hI q h).2.trans LL⟩) (by
      have : b * Real.log β * x ^ 2 ≤ b * x ^ 3 := by rw [pow_succ' x 2, ← mul_assoc]; gcongr; exact lβ.2
      have := bx (i := 3) (by omega)
      rw [xp 2 (by ring), Nat.cast_min]; exact le_min (by linarith [show 0 ≤ b * x ^ 3 by positivity]) (by linarith)) l I'
  obtain ⟨I₂, g, d₂, rn, hE⟩ := vars (β' := L ^ 3) (le_trans (by omega) (le_self_pow₀ L0 three_ne_zero)) ((pow_le_pow_right₀ L0 (by omega)).trans β₁) l (κ ^ 2) L I'
  have τt : (2 * t) ^ C₁ ≤ t ^ (2 * C₁) := by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have s1 : 400 ≤ s := by linarith
  have N3 : 3 ≤ κ ^ 2 := by exact_mod_cast (show (3 : ℝ) ≤ κ ^ 2 by linarith)
  have sN : √((κ ^ 2 : ℕ) : ℝ) = κ := by rw [Nat.cast_pow, Real.sqrt_sq κ.cast_nonneg]
  have key : ∀ q : Nat.Primes, ∃ z : (A.res q).M.F, q ∈ 𝓛 → nrm z ≤ 3 * s ∧ z.mean = 0 ∧ (f q ≤ t → nrm P ≤ 3 * s) ∧ (∀ i, md n m (g i) z ≤ 2 * C₁ + 4) ∧
      (∀ h E, JetTheory.Unif E → pr (fun ω => E ω ≠ JetTheory.rs _ (iv (coord β l)) ω) ≤ (q.1 : ℝ)⁻¹ → dist z (z1 (𝒮 q h).1 a b 1 E) ≤ 1) ∧
      ∀ u : A.M.F, (∀ i, md n m (g i) (A.reduceFiltration q u) ≤ (D + 1) * (3 * s) / κ) → nrm u ≤ 3 * (3 * s) →
        dist (A.reduceFiltration q P) z ^ 2 ≤ dist u P ^ 2 + (18 * (D + 1) + 127) * (s ^ 2 / κ) + 7 * κ * f q := fun q => by
    by_cases hq : q ∈ 𝓛; swap; · exact ⟨0, fun h => (hq h).elim⟩
    obtain ⟨q₁, q₂⟩ := hI q hq
    obtain ⟨q₃, q₄, L5⟩ : (L : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ 2 * L ∧ (400 : ℝ) ≤ L := ⟨by exact_mod_cast q₁, by exact_mod_cast q₂, by exact_mod_cast L4⟩
    have lq : Real.log q.1 ≤ 2 * t := (Real.log_le_log (y := L ^ 2) (by linarith) (by linarith)).trans_eq (by rw [Real.log_pow, ht]; rfl)
    obtain ⟨E, u, e₀, e₁⟩ := hE (q.1 ^ 1) ((pow_one _).trans_le (q₂.trans (LL.trans (pow_le_pow_right₀ L0 (by omega)))))
    have r₀ : ((q.1 ^ 1 : ℕ) : ℝ) / (L ^ 3 : ℕ) ≤ 1 / (4 * L) := by
      rw [pow_one, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]; linarith [mul_pos L0' L0', mul_le_mul_of_nonneg_left q₄ L0'.le, mul_le_mul_of_nonneg_left L2 L0'.le]
    have r₁ : 1 / (4 * (L : ℝ)) ≤ (q.1 : ℝ)⁻¹ := by rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
    have r₂ : (q.1 : ℝ)⁻¹ ≤ 1 / L := by rw [one_div]; exact inv_anti₀ L0' q₃
    have hm : 16 * (2 * √(2 * (1 / L)) + 2 * (1 / L) * Real.log q.1) ≤ 1 := by
      have i₁ : 1 / (L : ℝ) ≤ 1 / t ^ 4 := one_div_le_one_div_of_le (by positivity) (x4.trans xL)
      have i₂ : 1 / t ^ 4 * t ≤ 1 / 400 ^ 3 := by
        rw [show 1 / t ^ 4 * t = 1 / t ^ 3 by field_simp]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      have i₃ := mul_le_mul i₁ lq (Real.log_natCast_nonneg _) (by positivity)
      have i₄ := le_mul_of_one_le_right (show 0 ≤ 1 / t ^ 4 by positivity) t1
      have : √(2 * (1 / L)) ≤ 1 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      linarith
    have u₀ := (unif_pi_iff.1 u).1 none
    have h7 : 7 ≤ q.1 := by omega
    obtain ⟨m₁, m₂⟩ := loc (𝒥 := (𝒮 q h7).1) hZ hT (δ := 2 * C₁ + 4) (B := 3 * s) u (fun i s d h => (e₁ i s d (by omega)).trans (show _ ≤ 2 * (1 / (L : ℝ)) by
        have : (L : ℝ) * (L ^ 3 : ℕ) / β ≤ 1 / L := by
          rw [div_le_div_iff₀ (Nat.cast_pos.2 ((pow_pos L0 _).trans_le β₁)) L0', one_mul]
          exact_mod_cast le_trans (by rw [← pow_succ', ← pow_succ]; exact pow_le_pow_right₀ L0 (by omega)) β₁
        rw [one_div, mul_inv, ← one_div (L : ℝ)] at r₀; linarith)) hm (by omega) n₆ (by omega)
      (fun E E' u => ⟨h₁ _ _ _ (2 * t) a b (𝒮 q h7).2 (by linarith) lq ((τt.trans (pw (by omega))).trans ta) 1 ν _ E E' le_rfl (le_trans (by gcongr) n₁) (by omega)
          (le_trans (by gcongr) n₃) u t (by linarith),
        h₁ _ _ _ (2 * t) _ a' (𝒮 q h7).2 (by linarith) lq (τt.trans (pw (by omega))) 1 ν' _ E E' le_rfl
          (le_trans (mul_le_mul_of_nonneg_left τt (by linarith)) n₄) (by omega) (by simpa using τt.trans (pw (by omega))) u t (by linarith)⟩) n₂ n₅
      (by rw [Real.sqrt_sq (by positivity)]; apply le_of_eq; field_simp; ring) (by linarith) (by linarith) (by linarith) w₀ w₁ w₂ ab
      (by linarith [(bx (Nat.zero_le _)).2])
    have e := fP q hq h7 _ u₀ (e₀.trans (r₀.trans r₁))
    have z₀ := z_nrm (𝒥 := (𝒮 q h7).1) hZ u₀ a b (B := 3 * s) (by linarith) (by linarith)
    refine ⟨_, fun _ => ⟨z₀.1, z₀.2, fun h => ?_, m₁, fun h E' u' e' => z_hat hZ u₀ u' ((parts_lemma121 _ _ _).trans ((add_le_add e₀
      ((prob_congr₂ fun _ => ne_comm).trans_le e')).trans (by linarith))) hm a b, fun y y₁ y₂ => ?_⟩⟩
    · have := (z_nrm (𝒥 := (𝒮 q h7).1) hZ u₀ (t ^ (C₂ + 2 * C₁ + 1)) b (B := 2 * s) (by linarith) (by linarith)).1
      rw [← red_nrm q]
      exact (dist_triangle _ _ _).trans ((add_le_add (abs_le_of_sq_le_sq' (e.trans (h.trans_eq ts)) (by linarith)).2 this).trans (by linarith))
    · have i₁ := m₂ _ (A.reduceFiltration q P) _ y₁ ((red_nrm q y).trans_le y₂)
      have i₂ := pow_le_pow_left₀ dist_nonneg (red_lip q y P) 2
      have i₃ := fin_num (D := D + 1) (δ := 2 * C₁ + 4) (e := dist (A.reduceFiltration q P) (z1 (𝒮 q h7).1 (t ^ (C₂ + 2 * C₁ + 1)) b 1 (E none))) (by linarith) (by linarith)
        (le_trans (by gcongr; linarith) Ks.1) lg
      have i₄ := mul_le_mul_of_nonneg_left e (show (0 : ℝ) ≤ 7 * κ by positivity)
      rw [sN] at i₁; linarith
  choose z hz using key
  have c0 : (0 : ℝ) < 𝓛.card := by linarith [(bx (Nat.zero_le _)).1]
  have lg1 : 1 ≤ Real.log t := by linarith
  have fs' : ∑ q ∈ 𝓛, f q ≤ 4 * (s ^ 2 / κ / κ) * 𝓛.card := fs.trans (mul_le_mul_of_nonneg_right (by
    rw [div_div, ← mul_div_assoc, ← ts, div_le_div_iff₀ (by positivity) (by positivity)]
    have := (mul_le_mul l₃ l₃ κ.cast_nonneg (by positivity)).trans (show _ ≤ 4 * Real.log t ^ (C₂ + 2 * C₁ + 1 + 2 * (c + 1)) from
      le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ lg1 (Nat.le_add_left _ _)) (by norm_num)))
    linarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans t1)]) c0.le)
  obtain ⟨q₀, k₀, k₁⟩ := Finset.exists_le_of_sum_le (Finset.card_pos.1 (Nat.cast_pos.1 c0)) (f := f) (g := fun _ => t) (fs.trans (by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (div_le_self (by linarith) (one_le_pow₀ lg1)) c0.le))
  have RH : (t ^ (C₂ + 2)) ^ (D * κ ^ 2) * (b * x ^ 2) ≤ b * x ^ 3 := by
    rw [← pow_mul, ← mul_assoc _ D]
    exact (mul_le_mul_of_nonneg_right (tx (Nat.mul_le_mul_right _ K₃)) (by positivity)).trans_eq (by ring)
  obtain ⟨u, u₁, u₂, u₃, u₄⟩ := hD 𝓛 (insert (nm β l) (I₁ ∪ I₂)) (b * x ^ 2) (t ^ (C₂ + 2)) (3 * s) (2 * C₁ + 4) (κ ^ 2) Unit (fun q _ => z q) P (by linarith)
    (le_trans (by push_cast; linarith [mul_le_mul_of_nonneg_left Ks.2.2 (show 0 ≤ s by linarith)]) (pw (Nat.le_add_left 2 _))) N3 (by linarith) (by linarith) (by linarith) (RH.trans (bx (by omega)).1)
    (fun q h _ => (hz q h).1) (k.lo_mono _ _ _ _ _ _ _ (Finset.insert_subset_insert _ Finset.subset_union_left)
      (by rw [← hx, sq, ← mul_assoc]; gcongr; exact lβ.2) (pw (by omega)) lo) ((hz q₀ k₀).2.2.1 k₁)
  have ex : ∀ F : Nat.Primes → ℝ, MeanOverPrimesAndTests 𝓛 (fun q (_ : Unit) => F q) = (∑ q ∈ 𝓛, F q) / 𝓛.card := fun F => by simp [MeanOverPrimesAndTests]
  have mu : ∀ q ∈ 𝓛, ∀ i, md n m (g i) (A.reduceFiltration q u) ≤ (D + 1) * (3 * s) / κ := fun q hq i => by
    obtain ⟨M, hM⟩ := mk_mv hT A (𝒬 := 𝓛) (H := b * x ^ 2) (n := n) (l := m) (t := t) (g i) (rn _ Finset.subset_union_right i) (fun q h => by have := (hI q h).1; omega)
      (ht ▸ Real.log_le_log (by positivity) (by exact_mod_cast nL.le)) (nH.trans xx.2) (le_trans ((mul_le_mul_of_nonneg_right (show 4 ≤ t ^ 2 by linarith) (sq_nonneg t)).trans_eq (by ring)) (x4.trans xx.1))
    have := u₄ M (by
      rw [ex, div_le_iff₀' c0, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun q h => by rw [hM q h]; exact pow_le_pow_left₀ dist_nonneg ((hz q h).2.2.2.1 i) 2)
    refine (hM q hq _).ge.trans ((d_red hT k M hq u).trans (abs_le_of_sq_le_sq' (this.trans ?_) (by positivity)).2)
    have : 3 * s * (2 * C₁ + 4) ≤ (3 * s) ^ 2 / κ ^ 2 := by
      rw [le_div_iff₀ (by positivity), sq (3 * s), mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_trans (by gcongr; linarith) (l₄.trans (by linarith))) (by linarith)
    rw [mul_div_assoc, mul_pow (D + 1 : ℝ), div_pow, Nat.cast_pow]
    linarith [mul_le_mul_of_nonneg_left this D0, mul_nonneg (show 0 ≤ (D : ℝ) ^ 2 + 1 by positivity) (show 0 ≤ (3 * s) ^ 2 / κ ^ 2 by positivity)]
  have sm := Finset.sum_le_sum fun q h => (hz q h).2.2.2.2.2 u (mu q h) u₂
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at sm
  have fs'' := (mul_le_mul_of_nonneg_left fs' (show (0 : ℝ) ≤ 7 * κ by positivity)).trans_eq (show _ = 28 * (s ^ 2 / κ) * 𝓛.card by field_simp; ring)
  have s₁ : (∑ q ∈ 𝓛, dist (A.reduceFiltration q P) (z q) ^ 2) / 𝓛.card ≤ dist u P ^ 2 + (18 * D + 173) * (s ^ 2 / κ) := by rw [div_le_iff₀ c0]; linarith
  rw [ex, ex, sN, show D * (3 * s) ^ 2 / κ = 9 * D * (s ^ 2 / κ) by ring] at u₃
  have s₂ := (div_le_iff₀ c0).1 (show (∑ q ∈ 𝓛, dist (A.reduceFiltration q u) (z q) ^ 2) / 𝓛.card ≤ (27 * D + 173) * (s ^ 2 / κ) by linarith)
  have R1 := one_le_pow₀ (n := C₂ + 2) t1
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, r = (t ^ (C₂ + 2)) ^ (D + 1) := ⟨⟨_, by positivity⟩, rfl⟩
  have r3 : (3 : ℝ) ≤ r := by rw [hr, ← pow_mul]; exact le_trans (by linarith) (le_self_pow₀ t1 (by positivity))
  have u₅ := k.lo_mono _ _ _ _ _ r _ le_rfl (RH.trans (mul_le_mul_of_nonneg_left (px (show 3 ≤ 4 by omega)) (by linarith))) (hr ▸ pow_le_pow_right₀ R1 D.le_succ) u₁
  obtain ⟨y, -, -, y₁, y₂⟩ := k.lo_norm _ _ _ r u r3 u₅
  rw [Sh.clip_eq_self_of_within u₅.2.1] at y₁
  refine ⟨y.ctr, I₁ ∪ I₂, Finset.disjoint_union_left.2 ⟨d₁, d₂⟩, k.lo_mono _ _ _ _ _ _ _ le_rfl le_rfl (by rw [hr, ← pow_mul, ← pow_mul, ← mul_assoc]; exact pw (by omega)) y₂,
    Fil.mean_centered (L := A.M.Sub Unit) A.mass y, fun q => 2 * dist (A.reduceFiltration q u) (z q) ^ 2 + 8, fun _ => by positivity, ?_, fun q hq h E uE e => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have i₁ : 1 ≤ s ^ 2 / κ := (one_le_div (by linarith)).2 (by linarith)
    have i₂ : K * (s ^ 2 / κ) ≤ t / Real.log t ^ c := by
      rw [← mul_div_assoc, ← ts, div_le_div_iff₀ (by linarith) (by positivity), mul_right_comm, mul_comm t]
      exact mul_le_mul_of_nonneg_right (le_trans (by rw [pow_succ']; gcongr) l₂) (by linarith)
    have i₃ := mul_le_mul_of_nonneg_right K₅ (zero_le_one.trans i₁)
    linarith [mul_le_mul_of_nonneg_right (show 2 * ((27 * D + 173) * (s ^ 2 / κ)) + 8 ≤ t / Real.log t ^ c by linarith) c0.le]
  · have i₁ := (hz q hq).2.2.2.2.1 h E uE e
    have i₂ := dist_center_le_of_mean_eq_zero (A.reduceFiltration q y) (hz q hq).2.1
    have i₃ := (red_lip q y u).trans (y₁.trans (inv_le_one_of_one_le₀ (by linarith)))
    rw [reduction_center]
    have := pow_le_pow_left₀ dist_nonneg ((dist_triangle _ (z q) _).trans (add_le_add (i₂.trans ((dist_triangle _ (A.reduceFiltration q u) _).trans (add_le_add_left i₃ _))) i₁)) 2
    linarith [sq_nonneg (dist (A.reduceFiltration q u) (z q) - 2)]

end JetModuleSystems.U

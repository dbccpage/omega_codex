import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LevelDataStatements

open Filter Topology
noncomputable section
namespace HeightLimitLattices
open AbcFoundations MumfordTateTateForms
namespace Scales

theorem pow_between {l : ℕ} (hl : 2 ≤ l) {y : ℝ} (hy : 0 ≤ y) :
    ∃ c : ℕ, 1 ≤ c ∧ y ≤ c * Real.log l ∧ c * Real.log l ≤ y + Real.log l := by
  have h : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl)
  refine ⟨⌊y / Real.log l⌋₊ + 1, by omega, ?_, ?_⟩
  · have := Nat.lt_floor_add_one (y / Real.log l)
    rw [div_lt_iff₀ h] at this
    push_cast; exact this.le
  · have := Nat.floor_le (div_nonneg hy h.le)
    rw [le_div_iff₀ h] at this
    push_cast; linarith

theorem ev_log (K s e : ℝ) (he : 0 < e) : ∀ᶠ t : ℝ in atTop, K + s * Real.log (2 * t) ≤ e * t := by
  have h1 := (Real.isLittleO_log_id_atTop.const_mul_left s).def (half_pos he)
  filter_upwards [h1, eventually_ge_atTop ((K + s * Real.log 2) / (e / 2)), eventually_gt_atTop 0] with t a b c
  rw [Real.log_mul two_ne_zero c.ne']
  rw [div_le_iff₀ (half_pos he)] at b
  have := le_abs_self (s * Real.log t)
  simp only [Real.norm_eq_abs, id, abs_of_pos c] at a
  nlinarith

theorem le_of_log {x y : ℕ} (hy : 0 < y) (h : Real.log x ≤ Real.log y) : x ≤ y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · omega
  have := (Real.log_le_log_iff (by exact_mod_cast hx) (by exact_mod_cast hy)).1 h
  exact_mod_cast this

theorem log_rho {n ρ R lam : ℕ} {C' T : ℝ} (hC : 0 < C') (hT : 1 ≤ T) (hl : 1 ≤ lam)
    (hR : (R : ℝ) ≤ C' * ((lam : ℝ) ^ ρ * T ^ 5 + T ^ 3)) :
    Real.log ((2 * (2 * R + 1) ^ (n + 1) : ℕ) : ℝ) ≤
      Real.log 2 + (n + 1) * (Real.log (4 * C' + 1) + ρ * Real.log lam + 5 * Real.log T) := by
  have hl' : (1 : ℝ) ≤ lam := by exact_mod_cast hl
  have h1 : (1 : ℝ) ≤ (lam : ℝ) ^ ρ := one_le_pow₀ hl'
  have h2 : T ^ 3 ≤ T ^ 5 := pow_le_pow_right₀ hT (by norm_num)
  have h3 : 1 ≤ T ^ 3 := one_le_pow₀ hT
  have h4 : T ^ 5 ≤ (lam : ℝ) ^ ρ * T ^ 5 := le_mul_of_one_le_left (by positivity) h1
  have h5 : (2 * R + 1 : ℝ) ≤ (4 * C' + 1) * ((lam : ℝ) ^ ρ * T ^ 5) := by
    have := mul_le_mul_of_nonneg_left (h2.trans h4) hC.le
    nlinarith
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at h6
  push_cast at h6 ⊢
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  have : (0 : ℝ) ≤ n + 1 := by positivity
  have := mul_le_mul_of_nonneg_left h6 this
  linarith

end Scales
open Scales

theorem coreHead_of (hS : OneLevelDataStatement) (hD : LevelDataOfTorsionData) (hL : LimitInequalityStatement) : CoreHead := by
  intro A dg K _ hi n X l l' hl hl' ⟨C, c, ν, hc, hν, hlev⟩ k b₀ δ hδ
  by_contra hcon
  push Not at hcon
  obtain ⟨Ψ, hΨ, hD⟩ := hD K hi n X k
  obtain ⟨C', hC', hD⟩ := hD C c hc
  obtain ⟨c₁, hc₁, hS⟩ := hS n (2 * k) Ψ hΨ
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (n + 1) * ((n ^ (2 * k) : ℕ) : ℝ) + 1 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨I, hI⟩ := exists_nat_gt (16 * c₁ * (4 * κ + 1) + ((2 * k : ℕ) : ℝ) * κ)
  have p1 : 0 < 16 * c₁ * (4 * κ + 1) := by positivity
  have p2 : 0 ≤ ((2 * k : ℕ) : ℝ) * κ := by positivity
  have I0 : (0 : ℝ) < I := by linarith
  have I1 : 1 ≤ I := by exact_mod_cast I0
  obtain ⟨e₁, e0, eδ, e2⟩ : ∃ e₁ : ℝ, 0 < e₁ ∧ 2 * I * e₁ ≤ δ ∧ 2 * I * e₁ ≤ 1 / 2 := by
    have : 2 * I * (min δ (1 / 2) / (2 * I)) = min δ (1 / 2) := by field_simp
    exact ⟨min δ (1 / 2) / (2 * I), by positivity, this.le.trans (min_le_left _ _), this.le.trans (min_le_right _ _)⟩
  obtain ⟨J', hJ⟩ := exists_nat_one_div_lt e0
  obtain ⟨ι, κ', _, _, w, C₀, hS⟩ := hS (J' + 1) J'.succ_pos
  have ll : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl.one_lt)
  have ll' : 0 < Real.log l' := Real.log_pos (by exact_mod_cast hl'.one_lt)
  have hge : ∀ a, a ≤ l ^ a * l' ^ b₀ := fun a =>
    (Nat.lt_pow_self hl.one_lt).le.trans (Nat.le_mul_of_pos_right _ (pow_pos hl'.pos _))
  have tN : Tendsto (fun a => ((l ^ a * l' ^ b₀ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hge tendsto_id)
  have tt := Real.tendsto_log_atTop.comp tN
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 (((tt.eventually (ev_log
    (Real.log 2 + (n + 1) * Real.log (4 * C' + 1) + Real.log l + Real.log l') (5 * (n + 1)) e₁ e0)).and
    (tt.eventually (eventually_ge_atTop (2 * (b₀ * Real.log l') + 1)))).and
    ((tN.eventually (eventually_ge_atTop C)).and (eventually_ge_atTop 3)))
  have key : ∀ j : ℕ, ∃ (e : (Fin (2 * k) → Fin n) → ℤ) (gap r : ℝ) (N lam N₀ ϱ R : ℕ),
      Nonempty (Stage A Ψ e (J' + 1) w C₀ gap N lam I N₀ ϱ) ∧ Nonempty (Datum Ψ e C' (ν N₀) r R N lam N₀) ∧
      3 ≤ N₀ ∧ j ≤ N₀ ∧ (1 ≤ lam ∧ (lam : ℝ) ^ n ^ (2 * k) * Real.log N₀ ^ 5 ≤ r) ∧
      2 * (2 * R + 1) ^ (n + 1) ≤ ϱ ∧ gap ≤ c₁ * (4 * κ + 1) * e₁ * Real.log N₀ ∧
      I * e₁ / 2 * Real.log N₀ ≤ I * Real.log lam := by
    intro j
    obtain ⟨a, ha, e, hf, hs, hn⟩ := hcon (max j a₀)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ha₀ a ((le_max_right _ _).trans ha)
    have hja := (le_max_left _ _).trans ha
    have haN := hge a
    simp only [Function.comp] at h1 h2
    obtain ⟨N, hN⟩ : ∃ N, N = l ^ a * l' ^ b₀ := ⟨_, rfl⟩
    rw [← hN] at hf hs hn h1 h2 h3 haN
    have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    obtain ⟨t, ht⟩ : ∃ t, t = Real.log N := ⟨_, rfl⟩
    have hta : t = a * Real.log l + b₀ * Real.log l' := by
      have := hl.pos; have := hl'.pos
      rw [ht, hN]; push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [← ht] at h1 h2
    have b0 : 0 ≤ b₀ * Real.log l' := by positivity
    have t1 : 1 ≤ t := by linarith
    obtain ⟨b, b1, bl, bu⟩ := pow_between hl'.two_le (show 0 ≤ e₁ * t by positivity)
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = l' ^ b := ⟨_, rfl⟩
    have lam1 : 1 ≤ lam := hlam ▸ pow_pos hl'.pos _
    have lam0 : (0 : ℝ) < lam := by exact_mod_cast lam1
    obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log lam := ⟨_, rfl⟩
    have hΛb : Λ = b * Real.log l' := by rw [hΛ, hlam]; push_cast; rw [Real.log_pow]
    rw [← hΛb] at bl bu
    have q1 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have q2 : 0 ≤ (n + 1 : ℝ) * Real.log (4 * C' + 1) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have q3 : 0 ≤ 5 * (n + 1 : ℝ) * Real.log (2 * t) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have Λu : Λ ≤ 2 * (e₁ * t) := by linarith
    have Λ0 : 0 ≤ Λ := le_trans (by positivity) bl
    have IΛ : I * Λ ≤ 2 * I * e₁ * t := by nlinarith
    have IΛδ : I * Λ ≤ δ * t := IΛ.trans (mul_le_mul_of_nonneg_right eδ (by linarith))
    have IΛ2 : I * Λ ≤ 1 / 2 * t := IΛ.trans (mul_le_mul_of_nonneg_right e2 (by linarith))
    have IΛ0 : 0 ≤ I * Λ := by positivity
    obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = N * lam ^ I := ⟨_, rfl⟩
    have NN : N ≤ N₀ := hN₀ ▸ Nat.le_mul_of_pos_right _ (pow_pos lam1 _)
    have hT : Real.log N₀ = t + I * Λ := by
      rw [hN₀]; push_cast
      rw [Real.log_mul N0.ne' (by positivity), Real.log_pow, ht, hΛ]
    have T1 : 1 ≤ Real.log N₀ := by linarith
    have eN : l ^ a * l' ^ (b₀ + b * I) = N₀ := by rw [hN₀, hN, hlam]; ring
    have lev := hlev a (b₀ + b * I)
    rw [eN] at lev
    obtain ⟨lev⟩ := lev (h3.trans (by exact_mod_cast NN))
    obtain ⟨R, hR, dat⟩ := hD l' b N lam I N₀ (ν N₀) ((lam : ℝ) ^ n ^ (2 * k) * Real.log N₀ ^ 5) e hl' b1 hlam I1
      hN₀ (by omega) (by positivity) lev hf hn
    have hϱ := log_rho (n := n) hC' T1 lam1 hR
    obtain ⟨ϱ, eϱ⟩ : ∃ ϱ, ϱ = 2 * (2 * R + 1) ^ (n + 1) := ⟨_, rfl⟩
    rw [← eϱ, ← hΛ] at hϱ
    have lT : Real.log (Real.log N₀) ≤ Real.log (2 * t) := Real.log_le_log (by linarith) (by linarith)
    have lT' := mul_le_mul_of_nonneg_left lT (show (0 : ℝ) ≤ 5 * (n + 1) by positivity)
    have hϱ' : Real.log ϱ + Real.log l + Real.log l' ≤ κ * Λ := by rw [hκ]; linarith
    obtain ⟨d, -, dl, du⟩ := pow_between hl.two_le (Real.log_natCast_nonneg ϱ)
    obtain ⟨d', -, dl', du'⟩ := pow_between hl'.two_le (Real.log_natCast_nonneg ϱ)
    have lq : Real.log ((l ^ d : ℕ) : ℝ) = d * Real.log l := by push_cast; rw [Real.log_pow]
    have lq' : Real.log ((l' ^ d' : ℕ) : ℝ) = d' * Real.log l' := by push_cast; rw [Real.log_pow]
    have mκ : ((2 * k : ℕ) : ℝ) * (κ * Λ) ≤ I * Λ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) Λ0
    have m0 : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _
    have da : d * (2 * k) ≤ a := by
      have := mul_le_mul_of_nonneg_left (show d * Real.log l ≤ κ * Λ by linarith) m0
      have h : ((d * (2 * k) : ℕ) : ℝ) * Real.log l ≤ a * Real.log l := by rw [Nat.cast_mul]; linarith
      exact_mod_cast le_of_mul_le_mul_right h ll
    have db : d' * (2 * k) ≤ b * I := by
      have := mul_le_mul_of_nonneg_left (show d' * Real.log l' ≤ κ * Λ by linarith) m0
      have h : ((d' * (2 * k) : ℕ) : ℝ) * Real.log l' ≤ ((b * I : ℕ) : ℝ) * Real.log l' := by
        rw [Nat.cast_mul d', Nat.cast_mul b]
        have : I * Λ = b * I * Real.log l' := by rw [hΛb]; ring
        linarith
      exact_mod_cast le_of_mul_le_mul_right h ll'
    have short : ∀ ρ, |e ρ| * (lam : ℤ) ^ I ≤ N := fun ρ => by
      have h : |(e ρ : ℝ)| * (lam : ℝ) ^ I ≤ N := by
        have e1 : (lam : ℝ) ^ I = Real.exp (I * Λ) := by rw [Real.exp_nat_mul, hΛ, Real.exp_log lam0]
        have e3 : (N : ℝ) = Real.exp t := by rw [ht, Real.exp_log N0]
        have h := hs ρ
        rw [Real.rpow_def_of_pos N0, ← ht] at h
        rw [e1, e3]
        refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      exact_mod_cast h
    have st := hS A e N lam I N₀ ϱ (l ^ d) (l' ^ d') hN₀ (by omega) (pow_pos hl.pos _) (pow_pos hl'.pos _)
      (by rw [hN, ← pow_mul]; exact (pow_dvd_pow l da).mul_right _)
      (by rw [hlam, ← pow_mul, ← pow_mul]; exact pow_dvd_pow l' db)
      (le_of_log (pow_pos hl.pos _) (lq ▸ dl)) (le_of_log (pow_pos hl'.pos _) (lq' ▸ dl')) short
    refine ⟨e, _, _, N, lam, N₀, ϱ, R, st, dat, by omega, by omega, ⟨lam1, le_rfl⟩, eϱ.ge, ?_, ?_⟩
    · rw [lq, lq', mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc₁.le
      have g1 : Real.log N₀ / ((J' + 1 : ℕ) : ℝ) ≤ e₁ * Real.log N₀ := by
        push_cast
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hJ.le (by linarith)
      have g2 : e₁ * t ≤ e₁ * Real.log N₀ := mul_le_mul_of_nonneg_left (by linarith) e0.le
      have g3 : κ * Λ ≤ κ * (2 * (e₁ * Real.log N₀)) := mul_le_mul_of_nonneg_left (by linarith) κ0.le
      linarith
    · rw [← hΛ]
      have g2 : e₁ * Real.log N₀ ≤ e₁ * (2 * t) := mul_le_mul_of_nonneg_left (by linarith) e0.le
      have := mul_le_mul_of_nonneg_left (show e₁ * Real.log N₀ / 2 ≤ Λ by linarith) I0.le
      linarith
  choose e gap r N lam N₀ ϱ R st dat h3 hj hr hϱ hg hθ using key
  have tN₀ : Tendsto N₀ atTop atTop := tendsto_atTop_mono hj tendsto_id
  have fin := hL A dg Ψ (J' + 1) I w C₀ C' _ _ e gap (fun j => ν (N₀ j)) r N lam N₀ ϱ R J'.succ_pos
    (by positivity) (fun j => (st j).some) (fun j => (dat j).some) h3 tN₀ (hν.comp tN₀) hr hϱ hg hθ
  have := mul_lt_mul_of_pos_right (show 16 * c₁ * (4 * κ + 1) < I by linarith) e0
  linarith

end HeightLimitLattices

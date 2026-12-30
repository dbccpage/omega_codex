import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.GeneralLevelData

open Filter Topology
noncomputable section
namespace HeightLimitLattices
open AbcFoundations MumfordTateTateForms Scales Dat

theorem coreGen_of (hS : OneLevelDataStatement) (hL : LimitInequalityStatement) (A : Arith) (dg : Degree A) (K : IntermediateField ℚ ℂ)
    [NumberField K] (hi : Complex.I ∈ K) (n : ℕ) (X : GalRep K n) (l l' : ℕ) (hl : l.Prime) (hl' : l'.Prime)
    (hT : TorsionData X l l') (m k : ℕ) (Ψ : (Fin m → Fin n) → ℤ) (hΨ : ∃ v, Ψ ⬝ᵥ v = 1) (hψ : PM X k Ψ)
    (b₀ : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ e : (Fin m → Fin n) → ℤ,
      TensorConditionAtLevel X k (l ^ a * l' ^ b₀) e → (∀ i, |(e i : ℝ)| ≤ ((l ^ a * l' ^ b₀ : ℕ) : ℝ) ^ (1 - δ)) →
      TensorConditionAtLevel X k (l ^ a * l' ^ b₀ * l') e := by
  obtain ⟨C, c, ν, hc, hν, hlev⟩ := hT
  by_contra hcon
  push Not at hcon
  have hD := datumGen K hi n X m k Ψ hψ
  obtain ⟨C', hC', hD⟩ := hD C c hc
  obtain ⟨c₁, hc₁, hS⟩ := hS n m Ψ hΨ
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (n + 1) * ((n ^ m : ℕ) : ℝ) + 1 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨I, hI⟩ := exists_nat_gt (16 * c₁ * (4 * κ + 1) + (m : ℝ) * κ)
  have p1 : 0 < 16 * c₁ * (4 * κ + 1) := by positivity
  have p2 : 0 ≤ (m : ℝ) * κ := by positivity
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
  have key : ∀ j : ℕ, ∃ (e : (Fin m → Fin n) → ℤ) (gap r : ℝ) (N lam N₀ ϱ R : ℕ),
      Nonempty (Stage A Ψ e (J' + 1) w C₀ gap N lam I N₀ ϱ) ∧ Nonempty (Datum Ψ e C' (ν N₀) r R N lam N₀) ∧
      3 ≤ N₀ ∧ j ≤ N₀ ∧ (1 ≤ lam ∧ (lam : ℝ) ^ n ^ m * Real.log N₀ ^ 5 ≤ r) ∧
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
    obtain ⟨R, hR, dat⟩ := hD l' b N lam I N₀ (ν N₀) ((lam : ℝ) ^ n ^ m * Real.log N₀ ^ 5) e hl' b1 hlam I1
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
    have mκ : (m : ℝ) * (κ * Λ) ≤ I * Λ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) Λ0
    have m0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have da : d * m ≤ a := by
      have := mul_le_mul_of_nonneg_left (show d * Real.log l ≤ κ * Λ by linarith) m0
      have h : ((d * m : ℕ) : ℝ) * Real.log l ≤ a * Real.log l := by rw [Nat.cast_mul]; linarith
      exact_mod_cast le_of_mul_le_mul_right h ll
    have db : d' * m ≤ b * I := by
      have := mul_le_mul_of_nonneg_left (show d' * Real.log l' ≤ κ * Λ by linarith) m0
      have h : ((d' * m : ℕ) : ℝ) * Real.log l' ≤ ((b * I : ℕ) : ℝ) * Real.log l' := by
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

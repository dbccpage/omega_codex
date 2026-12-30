import Gln.GaussianModel.AbcAndZeta.WittVanishing.OneDenominator.Induction
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField MvPolynomial WittJet WittVector Size FiltrationCone

namespace WittVanishing

namespace PolynomialSystem

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {D : PolynomialSystem F ι}
  {R : Subring (𝓞 F)}

theorem ScaledSolution.exists_eventually_solutionWithLevels [DecidableEq ι]
    (S : ScaledSolution D R) :
    ∃ corner, ∀ᶠ k in stageUltrafilter F, ∃ Y : SolutionWithLevels S corner, Y.stage = k := by
  rw [← Ultrafilter.eventually_exists_iff]
  filter_upwards [S.eventually_exists_specializedSolution,
    S.eventually_exists_dualityLevels S.solutionPoint] with k ⟨Y, stage_eq⟩ window
  obtain ⟨corner, W, rfl, le_unit⟩ := window Y.reductionNumber
  exact ⟨corner, ⟨Y, W.unit, W.unit_pos, stage_eq ▸ W.jetDuality, le_unit⟩, stage_eq⟩

theorem ScaledSolution.hasVanishingChain (S : ScaledSolution D R) (N : ℕ) :
    D.HasVanishingChain N := by
  classical
  obtain ⟨corner, windows⟩ := S.exists_eventually_solutionWithLevels
  obtain ⟨_, vanish, ⟨Y, rfl⟩, large⟩ :=
    ((SolutionWithLevels.eventually_evalAtSolution_eq_zero windows).and
      (windows.and (eventually_le_prime fun _ ↦ (N + 1 : ℕ)))).exists
  exact Y.hasVanishingChain_of_eval_eq_zero (vanish Y rfl) (mod_cast large)

omit [NumberField F] [Fintype ι] in
theorem errorRatio_bounds_le_degree_pow {b : ℕ} (hn : D.n ∈ Set.Icc 1 b) (hk : 2 ^ 11 * b ≤ D.k) :
    2 ^ 126 * (b * D.n) ^ 2 * 2 ≤ D.k ^ (4 * D.s + 12) ∧
      2 ^ 31 * b * 2 * D.exponentRatio ^ (D.s + 2) ≤ D.k ^ (4 * D.s + 12) := by
  obtain ⟨n_pos, n_le⟩ := hn
  have k_pos : 0 < D.k := by omega
  constructor
  · calc _ ≤ 2 ^ 126 * (b * b) ^ 2 * 2 := by grw [n_le]
      _ ≤ (2 ^ 11 * b) ^ 12 := by
          linarith [Nat.pow_le_pow_right (n_pos.trans n_le)
            (show 4 ≤ 12 by omega), (b ^ 12).zero_le]
      _ ≤ D.k ^ (4 * D.s + 12) := pow_le_pow hk k_pos (by omega)
  · calc _ ≤ (2 ^ 11 * b) ^ 4 * (2 ^ 11 * b * D.k ^ 3) ^ (D.s + 2) := by
          gcongr ?_ * ?_ ^ _
          · linarith [Nat.le_self_pow four_ne_zero b, (b ^ 4).zero_le]
          · nlinarith [pow_pos k_pos 3]
      _ ≤ D.k ^ (4 * D.s + 12) := by
          grw [hk]
          exact le_of_eq (by ring)

theorem IsSolution.hasVanishingChain_of_scales {S : DigitHeight.HeightScales F D.n} {b u e Q : ℕ}
    {M : 𝓞 F} {x : ι → F} (solution : D.IsSolution R (u ^ e) (S.J / Q) M x)
    (presentations : S.SmallInterpolants R) (log_eq : Real.log u = S.J) (ne_zero : M ≠ 0)
    (coprime : IsCoprime (u : 𝓞 F) M) (hn : 0 < D.n)
    (card_le : Fintype.card (WittIndex D.depth) ≤ b) (hk : 2 ^ 11 * b ≤ D.k) (Q_eq : Q = D.k * e)
    (le_Q : D.k ^ (80 * (D.s + 3) * b) ≤ Q) (Q_le : Q ≤ S.W) (N : ℕ) : D.HasVanishingChain N := by
  have : Nonempty ι := ⟨D.u⟩
  have count : (D.s + 2) * Fintype.card ι * D.n ≤ b := D.card_wittIndex ▸ card_le
  have n_le : D.n ≤ b := (Nat.le_mul_of_pos_left _ (by positivity)).trans count
  have k_pos : 0 < D.k := by omega
  have variables_le : Fintype.card ι ≤ D.k := by
    grw [← hk, ← count, ← hn.nat_succ_le]
    lia
  let j := Nat.log 2 (D.k ^ (4 * D.s + 12))
  have lt : D.k ^ (4 * D.s + 12) < 2 ^ j * 2 := Nat.lt_pow_succ_log_self one_lt_two _
  obtain ⟨sq_le, growth_le⟩ :
      2 ^ 126 * (b * D.n) ^ 2 ≤ 2 ^ j ∧ 2 ^ 31 * b * D.exponentRatio ^ (D.s + 2) ≤ 2 ^ j := by
    obtain ⟨sq_le, growth_le⟩ := D.errorRatio_bounds_le_degree_pow ⟨hn, n_le⟩ hk
    exact ⟨(Nat.lt_of_mul_lt_mul_right (sq_le.trans_lt lt)).le, by linarith⟩
  have pow_le := calc (2 ^ j) ^ (20 * b)
    _ ≤ (D.k ^ (4 * D.s + 12)) ^ (20 * b) := by grw [Nat.pow_log_le_self 2 (by positivity)]
    _ = D.k ^ (80 * (D.s + 3) * b) := by ring
    _ ≤ Q := le_Q
  let scaled : ScaledSolution D R :=
    { S with
      smallInterpolants₂ := presentations, u, log_eq, Q, Q_le, e, x, ne_zero, coprime
      offset := M
      isSolution := solution
      exponent_eq := Q_eq
      card_le := variables_le
      nonempty := ⟨0, D.u⟩
      depth_mem _ := ⟨hn, le_rfl⟩
      errorRatio := 2 ^ j
      exists_errorRatio_eq := ⟨j, rfl⟩
      mul_le_errorRatio := by grw [card_le, sq_le]
      le_errorRatio := by grw [card_le, growth_le]
      pow_le := (Nat.pow_le_pow_right (by positivity) (by omega)).trans pow_le }
  exact scaled.hasVanishingChain N

end PolynomialSystem

theorem hasVanishing_of_smallInterpolants {F : Type} [Field F] [NumberField F]
    {R : Subring (𝓞 F)} {a b s n k Q : ℕ} {Λ H : ℝ} (hn : 0 < n) (hb : (s + 2) * (a + 1) * n ≤ b)
    (hk : 2 ^ 11 * b ≤ k) (dvd : k ∣ Q) (le_Q : k ^ (80 * (s + 3) * b) ≤ Q) (small : Q ^ 2 * Λ ≤ H)
    (supply : ∀ J, H ≤ Q * J →
      ∃ S : DigitHeight.HeightScales F n, Nonempty (S.SmallInterpolants R) ∧ Q ≤ S.W ∧ S.J = J) :
    HasVanishing R a s n k Λ H := by
  have n_le : n ≤ b := (Nat.le_mul_of_pos_left n (by positivity)).trans hb
  have k_pos : 0 < k := by omega
  have Q_pos : 0 < Q := (pow_pos k_pos _).trans_le le_Q
  obtain ⟨e, Q_eq⟩ := dvd
  have e_pos : (0 : ℝ) < e := mod_cast Nat.pos_of_mul_pos_left (Q_eq ▸ Q_pos)
  intro θ H_le M M_mem ne_zero
  obtain ⟨J, rfl⟩ : ∃ J, θ = e * J := ⟨θ / e, by field⟩
  have size_eq : k * (e * J) = Q * J := by rw [Q_eq, Nat.cast_mul, mul_assoc]
  rw [size_eq] at H_le M_mem
  obtain ⟨u, coprime, le_log, log_le⟩ :
      ∃ u : ℕ, IsCoprime (u : 𝓞 F) M ∧ Real.log u ∈ Set.Icc J (2 * J) := by
    obtain ⟨S, -, Q_le, rfl⟩ := supply J H_le
    have J_pos := S.J_pos
    have norm_le : 4 * meanLogAbs (M : F) ≤ S.J ^ 2 := by
      grw [meanLogAbs_le_logHouse, M_mem.2, Q_le]
      exact S.scales.le_monomial
    obtain ⟨u, coprime, lower, upper⟩ :=
      S.exists_isCoprime_log_mem_Ioc ne_zero norm_le (Y := 2 * S.J) (by positivity)
    have half : S.U / 2 ≤ S.J := S.scales.le_monomial
    exact ⟨u, coprime.symm, by linarith, upper⟩
  refine ⟨u ^ e, by simp [mul_left_comm (2 : ℝ), e_pos, le_log, log_le], ?_⟩
  intro ι _ D variables_le s_eq n_eq k_eq x (solution : D.IsSolution R (u ^ e) Λ M x) N
  subst s_eq n_eq k_eq
  show D.HasVanishingChain N
  have H_le_log : H ≤ Q * Real.log u := by grw [H_le, le_log]
  obtain ⟨S, ⟨presentations⟩, Q_le, J_eq⟩ := supply _ H_le_log
  have Λ_le : Λ ≤ S.J / Q := by
    rw [le_div_iff₀' (by positivity), J_eq]
    exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 Q_pos)
  have relation_mem (l) : D.relation l ∈ smallPolysOver D.k (R.logHouseBall (S.J / Q)) ι :=
    smallPolysOver_mono le_rfl (R.logHouseBall_mono Λ_le) (solution.relation_mem l)
  replace solution : D.IsSolution R (u ^ e) (S.J / Q) M x := { solution with relation_mem }
  have card_le : Fintype.card (WittIndex D.depth) ≤ b := by
    grw [D.card_wittIndex, variables_le, hb]
  exact solution.hasVanishingChain_of_scales presentations J_eq.symm ne_zero coprime hn card_le hk
    Q_eq le_Q Q_le N

end WittVanishing

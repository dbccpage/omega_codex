import Gln.GaussianModel.AbcAndZeta.Zeta.HeightLowerBound.Main
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Main
later_mathlib

open Function Filter Set Discrete CatZeroCone NumberField ModP FiltrationCone HeightUpperBound
  DigitProfile Real

noncomputable section

namespace ExplicitFormula

theorem Ladder.exists_le_two_pow_and_log_le {G : Type} {q A : ℝ} (hq : 1 ≤ q) (hA : 0 < A)
    (w₀ : ℕ) : ∃ K > 0, ∀ {N : ℕ} (T : Ladder G N q), ∃ w ≥ w₀,
      (∀ i, 2 * q * T.scale i ≤ 2 ^ w) ∧ ∀ i, log (A * (w + 1) ^ 2) ≤ K * T.rate i := by
  let c := A * (w₀ + 4) ^ 2
  refine ⟨2 * c + 2, by positivity, fun {N} T => ?_⟩
  set x := T.step
  have x_pos : 0 < x := T.step_pos hq
  let w := w₀ + ⌈2 * (N * x)⌉₊
  refine ⟨w, w₀.le_add_right _, fun i => (T.mul_scale_le hq i.2).trans ?_, fun i => ?_⟩
  · refine le_pow_of_log_le two_pos ?_
    grw [log_exp, Nat.cast_add, ← Nat.le_ceil, ← w₀.cast_nonneg, ← log_two_gt_d9]
    linarith [(by positivity : 0 ≤ N * x)]
  have one_le : (1 : ℝ) ≤ N := mod_cast i.pos
  have w_le : w + 1 ≤ (w₀ + 4) * (N * exp x) := by
    grw [Nat.cast_add, Nat.ceil_lt_add_one (by positivity), ← add_one_le_exp]
    nlinarith [(by positivity : 0 ≤ w₀ * (N * x)), w₀.cast_nonneg (α := ℝ)]
  calc _ ≤ log (c * (N * exp x) ^ 2) := by grw [w_le, mul_pow, ← mul_assoc]
    _ = log c + 2 * (log N + x) := by simp (disch := positivity) [log_mul]
    _ ≤ c + 2 * T.rate i := by
        grw [log_le_self (x := c) (by positivity), rate]
        linarith [(by positivity : 0 ≤ i * x)]
    _ ≤ _ := by linear_combination c * T.one_le_two_mul_rate hq i

variable {L : Type} [Field L] [NumberField L] [Fact (IsSquare (-1 : L))]

theorem Ladder.exists_nearHeightLEOn_windowProfile (X : FiltrationCone L) (G : Type) [Fintype G]
    [DecidableEq G] {q : ℝ} (hq : 2 ≤ q) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ w : ℕ in atTop,
      ∀ {N : ℕ} {z : ℝ} (T : Ladder G N q) {n : Fin N → ℕ},
        (∀ i, w ^ 2 ≤ z / n i) → (∀ i, exp (z / n i) ≤ n i) →
        ∃ (γ : Type) (_ : Fintype γ) (_ : Nonempty γ), ∀ i,
          NearHeightLEOn X (n i ^ 2 / (8 ^ w * z ^ 2) * √(Fintype.card (γ × G) * z))
            (houseBall (exp z)) (T.windowProfile (γ := γ) n i)
            (Fintype.card γ * (z * lebesgueWeight (windowStack q (T.scale i) (n i)) +
              C * (T.scale i * n i ^ 2 * log (z / n i)))) := by
  classical
  obtain ⟨C, hC, upper⟩ := exists_nearHeightLEOn_windowStack X hq
  refine ⟨C, hC, ?_⟩
  have grows : Tendsto (fun w : ℕ => (w : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_forall_ge_atTop upper, eventually_ge_atTop (64 * 8)]
    with w upper le_w N z T n le_y le_n
  choose m m_pos bound using fun i => upper (z / n i) (le_y i) (n i) (le_n i)
  have : NeZero (∏ i, m i) := .of_pos (Finset.prod_pos fun i _ => m_pos i)
  let γ := Fin (∏ i, m i)
  refine ⟨γ, inferInstance, inferInstance, fun i => ?_⟩
  have n_pos : (0 : ℝ) < n i := (exp_pos _).trans_le (le_n i)
  have z_pos : 0 < z := (div_pos_iff_of_pos_right n_pos).1 ((le_y i).trans_lt' (by positivity))
  have copies := bound i γ (by simp [γ, Finset.dvd_prod_of_mem]) _
    (T.one_le_scale (one_le_two.trans hq) i)
  rw [div_mul_cancel₀ z n_pos.ne'] at copies
  have exponent := calc log (8 ^ w)
    _ ≤ w * (64 * 8) / 64 := by
        grw [log_pow, log_le_self (by norm_num)]
        linarith
    _ ≤ z / n i / 64 := by grw [← le_y, sq, show (64 * 8 : ℝ) ≤ w from mod_cast le_w]
  have distance : n i ^ 2 / (exp (z / n i / 64) * z ^ 2) * √(Fintype.card γ * z) ≤
      n i ^ 2 / (8 ^ w * z ^ 2) * √(Fintype.card (γ × G) * z) := by
    grw [← le_exp_of_log_le exponent, Fintype.card_le_of_embedding (.sectL γ (T.sheet i))]
  have on_sheet (b : γ) : windowStack q (T.scale i) (n i) = T.windowProfile n i (b, T.sheet i) :=
    (if_pos rfl).symm
  have off_sheet (k) (off : k ∉ range (Embedding.sectL γ (T.sheet i))) :
      T.windowProfile n i k = 0 :=
    if_neg fun eq => off ⟨k.1, Prod.ext rfl eq⟩
  exact (copies.mono distance le_rfl le_rfl).of_comp _ on_sheet off_sheet

variable (L) [IsGalois ℚ L]

theorem exists_castelnuovoSeveri : ∃ q > (1 : ℝ), ∃ Q : ℕ, (2 * q) ^ 2 ≤ Q ∧
    CastelnuovoSeveri (fun σ : Gal(L/ℚ) => LSeries.roughPart Q (frobeniusVonMangoldt L σ)) q := by
  classical
  obtain ⟨A⟩ := (AdelicModel.nonempty L).map FiltrationCone.mk
  obtain ⟨𝔮, -⟩ := PadicPoint.exists_lt_p L 0
  have hq : (2 : ℝ) ≤ 𝔮.p := mod_cast 𝔮.prime.out.two_le
  obtain ⟨C, hC, upper⟩ := Ladder.exists_nearHeightLEOn_windowProfile A Gal(L/ℚ) hq
  obtain ⟨w₀, upper⟩ := eventually_atTop.1 upper
  obtain ⟨ω, Q, le_Q, hQ⟩ := Ladder.exists_isLargePrime A 𝔮
  have log_pos := hQ.prime.log_pos
  have one_le := one_le_two.trans hq
  obtain ⟨K, hK, below⟩ :=
    Ladder.exists_le_two_pow_and_log_le (A := 4 * log Q) one_le (by positivity) (w₀ + Q)
  set d := Fintype.card Gal(L/ℚ)
  let C' := 2 * (17 / 16 * (𝔮.p - 1) * log Q + d)
  have hC' : 0 < C' := by positivity [sub_pos.2 (one_lt_two.trans_le hq)]
  refine ⟨𝔮.p, by linarith, Q, mod_cast le_Q, d * (C * (K + 3) + C' * 2), by positivity,
    fun N T h => ?_⟩
  obtain ⟨w, le_w, wide, rate⟩ := below T
  let a := 4 * log Q * (w + 1) ^ 2
  have Q_le : Q ≤ 2 ^ w := le_trans (by omega) w.lt_two_pow_self.le
  refine Ladder.primeSideLEDegrees_of_nat (one_lt_two.trans_le hq) a fun n large => ?_
  let M := ∑ i, n i
  let r := 2 * M * (w + 1) ^ 2
  let z := (r + 1) * log Q + M / d * log 𝔮.p
  rw [← Nat.cast_sum] at large
  have n_le (i) : n i ≤ M := Finset.single_le_sum (by simp) (Finset.mem_univ i)
  have n_pos (i) : (0 : ℝ) < n i := (exp_pos _).trans_le (large i)
  have M_pos (i) : (0 : ℝ) < M := (n_pos i).trans_le (mod_cast n_le i)
  have one_lt (i) : 1 < n i :=
    mod_cast (one_lt_exp_iff.2 (by positivity [n_pos i, M_pos i])).trans_le (large i)
  have le_ratio (i) : w ^ 2 ≤ z / n i := (le_div_iff₀ (n_pos i)).2 <|
    calc (w : ℝ) ^ 2 * n i ≤ r := mod_cast by grw [n_le i]; grind
      _ ≤ z := hQ.le_size r M
  have ratio_le (i) : z / n i ≤ a * (M / n i) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (n_pos i)]
    calc z ≤ 2 * r * log Q := hQ.size_le (by grind [n_le i, one_lt i])
      _ = a * M := by push_cast [r, a]; ring
  obtain ⟨γ, _, _, heights⟩ := upper w (by omega) T le_ratio fun i => by grw [ratio_le, large i]
  let size (i) := T.scale i * n i ^ 2
  let loss := ∑ i, size i * T.rate i
  have errors (i) : C * (size i * log (z / n i)) + C' * size i ≤
      (C * K + C' * 2) * (size i * T.rate i) + C * (size i * log (M / n i)) := by
    have ⟨s_pos, n_pos, M_pos⟩ := And.intro (T.scale_pos i) (And.intro (n_pos i) (M_pos i))
    have log_le : log (z / n i) ≤ K * T.rate i + log (M / n i) := by
      grw [ratio_le, log_mul (by positivity) (by positivity), rate i]
    linear_combination C * size i * log_le + C' * size i * T.one_le_two_mul_rate one_le i
  have small : ∑ i, size i * log (M / n i) ≤ 3 * loss := by
    simpa [M] using T.sum_mul_log_div_le one_le n_pos
  let mainTerm := degreeProduct (T.trapezoidSum (n ·))
  calc primeSide (LSeries.roughPart Q <| frobeniusVonMangoldt L ·) (T.trapezoidSum (n · - 1))
    _ ≤ mainTerm + d * ∑ i, (C * (size i * log (z / n i)) + C' * size i) :=
        T.primeSide_le_of_nearHeightLEOn hQ wide Q_le one_lt le_rfl rfl heights
    _ ≤ mainTerm + d * ((C * K + C' * 2) * loss + C * (3 * loss)) := by
        grw [errors, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, small]
    _ = mainTerm + d * (C * (K + 3) + C' * 2) * loss := by ring

end ExplicitFormula

import Gln.ForMathlib.Growth.Magnitudes
import Gln.ForMathlib.NumberField.Prime.Counting
import Gln.ForMathlib.NumberField.House.Ball
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.DivisorPairing
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Main
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module WittVanishing ModP Finset EuclideanCone ParabolicBundle CatZeroCone Discrete
open Real (exp log)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (F n) in
structure HeightScales extends FiltrationCone F where
  L : ℕ
  J : ℝ
  depth_pos : 0 < n
  le_L : 1000 * n ≤ L
  log_finrank_le : log (finrank ℚ F) ≤ L
  J_le_exp : J ≤ exp L
  le_J : L ^ (2 ^ 21 * n) ≤ J

theorem exists_heightScales {y J : ℝ} (hn : 0 < n) (hy : 2 ^ 44 * n ^ 2 ≤ y)
    (log_le : log (finrank ℚ F) ≤ y) (hJ : (2 * y) ^ (2 ^ 21 * n) ≤ J) :
    ∃ S : HeightScales F n, y ≤ S.L ∧ S.J = J := by
  set N := 2 ^ 21 * n with N_eq
  have one_le : (1 : ℝ) ≤ N := mod_cast by omega
  replace hy : 4 * N ^ 2 ≤ y := hy.trans_eq' (mod_cast by ring)
  obtain ⟨w, le, lt⟩ := exists_nat_pow_near (hJ.trans' (one_le_pow₀ (by nlinarith)))
    (one_lt_pow₀ one_lt_two (by omega : N ≠ 0))
  let L : ℕ := 2 ^ w
  replace le : (L : ℝ) ^ N ≤ J := by simpa [L, ← pow_mul, mul_comm] using le
  replace lt : J < (2 * L) ^ N := by simpa [L, ← pow_mul, ← pow_succ', mul_comm] using lt
  have y_le : y ≤ L := by linarith [lt_of_pow_lt_pow_left₀ N (by positivity) (hJ.trans_lt lt)]
  have le_exp := calc (2 * L : ℝ)
    _ ≤ (L / N) ^ 2 / 2 := by
        rw [div_pow, div_div, le_div_iff₀ (by positivity)]
        nlinarith [hy.trans y_le]
    _ ≤ exp (L / N) := by simpa using Real.pow_div_factorial_le_exp (L / N) (by positivity) 2
  have J_le : J ≤ exp L := by
    grw [lt, le_exp, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]
  have le_L : 4 * N ^ 2 ≤ L := mod_cast hy.trans y_le
  have ⟨A⟩ := AdelicModel.nonempty F
  exact ⟨⟨⟨A⟩, L, J, hn, by nlinarith, log_le.trans y_le, J_le, le⟩, y_le, rfl⟩

namespace HeightScales

variable (S : HeightScales F n)

def W : ℕ := S.L ^ (32 * n)

def U : ℕ := S.W ^ 16

def V : ℕ := S.U ^ 64

def θ : ℝ := S.J / S.U ^ 8

theorem pow_le_W {y : ℝ} (le : y ≤ S.L ^ 32) (nonneg : 0 ≤ y := by positivity) : y ^ n ≤ S.W := by
  grw [le, W, Nat.cast_pow, pow_mul]

theorem pow_mul_pow_le_W {y : ℕ} (le : y ≤ S.L) : S.L ^ 8 * y ^ n ≤ S.W := by
  have depth_pos := S.depth_pos
  grw [le, ← pow_add]
  exact Nat.pow_le_pow_right (S.le_L.trans_lt' (by positivity)) (by omega)

def scales : Magnitudes ![1, 1000, 1, 1] where
  var := ![n, S.L / n, S.W / S.L ^ 32, S.J / S.V ^ 64]
  le_var := by
    have depth_pos := S.depth_pos
    have L_pos : 0 < S.L := S.le_L.trans_lt' (by positivity)
    have V_pos : 0 < S.V := pow_pos (pow_pos (pow_pos L_pos _) _) _
    have le_W : (S.L : ℝ) ^ 32 ≤ S.W := mod_cast Nat.pow_le_pow_right L_pos (by omega)
    have le_J : (S.V : ℝ) ^ 64 ≤ S.J := by
      simp only [V, U, W, Nat.cast_pow, ← pow_mul]
      exact S.le_J.trans_eq' (congrArg _ (by ring))
    have le_L : (1000 * n : ℝ) ≤ S.L := mod_cast S.le_L
    simpa (disch := positivity) [Fin.forall_fin_succ, le_div_iff₀, Nat.succ_le_iff, depth_pos,
      le_W, le_J] using le_L

instance : S.scales.IsMonomial n ⟨1, Pi.single 0 1⟩ := S.scales.isMonomial_var 0

instance : S.scales.IsMonomial S.L ⟨1, ![1, 1, 0, 0]⟩ := S.scales.isMonomial_of_var_eq 1 n

instance : S.scales.IsMonomial S.W ⟨1, ![32, 32, 1, 0]⟩ :=
  S.scales.isMonomial_of_var_eq 2 (S.L ^ 32)

instance : S.scales.IsMonomial S.U ⟨1, 16 • ![32, 32, 1, 0]⟩ := by
  simpa only [U, Nat.cast_pow] using S.scales.isMonomial (S.W ^ 16)

instance : S.scales.IsMonomial S.V ⟨1, 1024 • ![32, 32, 1, 0]⟩ := by
  simpa only [V, Nat.cast_pow] using S.scales.isMonomial (S.U ^ 64)

instance : S.scales.IsMonomial S.J ⟨1, ![2 ^ 21, 2 ^ 21, 2 ^ 16, 1]⟩ :=
  S.scales.isMonomial_of_var_eq 3 (S.V ^ 64)

instance {m} [h : S.scales.IsMonomial (S.J / S.U ^ 8) m] : S.scales.IsMonomial S.θ m := h

theorem thousand_le_U : (1000 : ℝ) ≤ S.U := S.scales.le_monomial

theorem J_pos : 0 < S.J := S.scales.pos_of_isMonomial

theorem θ_pos : 0 < S.θ := S.scales.pos_of_isMonomial

def Λ : ℝ≥0 := ⟨S.U ^ 32 * S.J, by positivity [S.J_pos]⟩

instance {m} [h : S.scales.IsMonomial (S.U ^ 32 * S.J) m] : S.scales.IsMonomial S.Λ m := h

theorem Λ_pos : (0 : ℝ) < S.Λ := S.scales.pos_of_isMonomial

theorem sq_le_exp {y : ℝ} (le : 2 * S.L ≤ y) : S.J ^ 2 ≤ exp y := by
  have J_pos := S.J_pos
  grw [S.J_le_exp, ← Real.exp_nat_mul, ← le, Nat.cast_two]

instance {m} [S.scales.IsMonomial (S.J ^ 2)⁻¹ m] :
    S.scales.IsBoundedBy (exp (-S.U)) ⟨|m.coeff|, m.exponent⟩ :=
  S.scales.boundedBy_of_nonneg_of_le (x := (S.J ^ 2)⁻¹) <| (Real.exp_neg _).trans_le
    (inv_anti₀ S.scales.pos_of_isMonomial (S.sq_le_exp S.scales.le_monomial))

theorem exists_isCoprime_log_mem_Ioc {t : 𝓞 F} (ht : t ≠ 0) (le : 4 * meanLogAbs (t : F) ≤ S.J ^ 2)
    {Y : ℝ} (hY : 0 ≤ Y) : ∃ Q : ℕ, IsCoprime t Q ∧ log Q ∈ Set.Ioc (Y - S.U / 2) Y := by
  let N := exp (3 * S.L)
  have le_N : S.J ^ 2 ≤ N := S.sq_le_exp S.scales.le_monomial
  have norm_small := calc 4 * (finrank ℚ F * meanLogAbs (t : F))
    _ = finrank ℚ F * (4 * meanLogAbs (t : F)) := by ring
    _ ≤ exp S.L * exp (2 * S.L) := by
        have nonneg := meanLogAbs_nonneg t
        grw [Real.le_exp_of_log_le S.log_finrank_le, le, S.sq_le_exp le_rfl]
    _ = N := (Real.exp_add ..).symm.trans (congrArg _ (by ring))
  obtain ⟨q, prime, mem, coprime⟩ := (outsideFewPrimes_isCoprime ht).exists_prime_mem_Ioc_sq
    (le_N.trans' S.scales.le_monomial) norm_small
  have log_le : log q ≤ S.U / 2 := by
    grw [Real.log_le_iff_le_exp (mod_cast prime.pos), mem.2, ← Real.exp_nat_mul,
      Nat.cast_two, (S.scales.le_monomial : 2 * (3 * S.L) ≤ (S.U / 2 : ℝ))]
  obtain ⟨M, lt_log, le_Y⟩ := exists_log_pow_mem_Ioc prime.one_lt hY
  exact ⟨q ^ M, by simpa using coprime.symm.pow_right, by linarith, le_Y⟩

abbrev Cone : Type 1 := S.toFiltrationCone

abbrev ht (x : S.Cone) : ℝ := FiltrationCone.lipschitzHeight S.Λ 0 x

variable {S} {w η : S.Cone} {u : 𝓞 F}

theorem ht_nonneg : 0 ≤ S.ht w := FiltrationCone.lipschitzHeight_nonneg

theorem excess_le (hu : meanLogAbs (u : F) ≤ S.U * S.J) (low : S.ht η ≤ S.J / S.U ^ 24)
    (η_le : ‖η‖ ≤ S.U ^ 2) {Λ : ℝ≥0} (hΛ : S.U ^ 4 * S.J ≤ Λ) :
    (S.divisorPairing u).excess w η ≤
      FiltrationCone.lipschitzHeight Λ 0 w + S.J / S.U ^ 11 * ‖w‖ := by
  have J_pos := S.J_pos
  have lipschitz : 2 * (meanLogAbs (u : F) * ‖η‖) ≤ S.U ^ 4 * S.J := by
    have nonneg := norm_nonneg η
    grw [hu, η_le]
    exact S.scales.le_monomial
  have root : √(meanLogAbs (u : F) * (2 * S.ht η)) ≤ S.J / S.U ^ 11 := by
    have nonneg : 0 ≤ S.ht η := ht_nonneg
    rw [Real.sqrt_le_left (by positivity)]
    grw [hu, low]
    exact S.scales.le_monomial
  grw [FiltrationCone.excess_le_add_sqrt (lipschitz.trans hΛ) (Λ' := S.Λ)
      (lipschitz.trans S.scales.le_monomial),
    mul_le_mul_of_nonneg_left root (norm_nonneg w), mul_comm]

end HeightScales

end DigitHeight

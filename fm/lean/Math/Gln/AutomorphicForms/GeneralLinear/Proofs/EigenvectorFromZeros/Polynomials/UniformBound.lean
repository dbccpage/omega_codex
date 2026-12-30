import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.RankinSelbergZeros
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.CauchyPowerSeries

open Finset Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PolynomialUniformBound
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.SymmetricGeneratingFunctions

theorem ex_f' (Q : ℝ) (Q0 : 0 ≤ Q) (a : Multiset ℂ) : ∀ N, a.card ≤ N → (∀ z ∈ a, ‖z‖ ≤ Q) →
    ∃ f : ℕ → ℂ, (∀ i, ‖f i‖ ≤ Q) ∧ ∏ i ∈ range N, (1 + C (f i) * X) = LinearFactorProduct₂ a := by
  induction a using Multiset.induction_on with
  | empty => exact fun N _ _ => ⟨0, by simpa using Q0, by simp [LinearFactorProduct₂]⟩
  | cons z a ih =>
    rintro (_ | N) h hz
    · simp at h
    obtain ⟨f, hb, hf⟩ := ih N (by simpa using h) fun w hw => hz w (Multiset.mem_cons_of_mem hw)
    exact ⟨fun i => Nat.casesOn i z f, fun i => by
      cases i with
      | zero => exact hz z (Multiset.mem_cons_self z a)
      | succ i => exact hb i, by rw [prod_range_succ', hf, EE_cons_eq_mul_one_add]; rfl⟩

theorem row_bd {Q : ℝ} (hQ : 2 ≤ Q) {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ ≤ Q) (x : ℕ) : ∀ i, ‖(row z i).coeff x‖ ≤ (Q ^ 2) ^ x := by
  induction x with
  | zero =>
    intro i
    cases i with
    | zero => simp [row, G1]
    | succ i => simp [row, PowerSeries.coeff_X_pow_mul']
  | succ x ih =>
    intro i
    rw [row_succ, pow_succ]
    have p : 0 ≤ (Q ^ 2) ^ x := by positivity
    have h1 : ‖z i * (row z i).coeff x‖ ≤ Q * (Q ^ 2) ^ x := by
      rw [norm_mul]; exact mul_le_mul (hz i) (ih i) (norm_nonneg _) (by linarith)
    have h2 : ‖(if i = 0 then 0 else (row z (i - 1)).coeff x : ℂ)‖ ≤ (Q ^ 2) ^ x := by
      split_ifs
      · simpa using p
      · exact ih _
    have hq : Q + 1 ≤ Q ^ 2 := by nlinarith
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    calc Q * (Q ^ 2) ^ x + (Q ^ 2) ^ x = (Q ^ 2) ^ x * (Q + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq p

theorem norm_schur_zero {N : ℕ} (z) : ‖schurFunction (N := N) z 0‖ = 1 := by
  have := Matrix.det_permute (Fin.revPerm (n := N)) (.of fun j i : Fin N => (row z i).coeff j)
  rw [Matrix.det_of_lowerTriangular (.of fun j i : Fin N => (row z i).coeff j) fun j i h => by
    simp [row, PowerSeries.coeff_X_pow_mul', show ¬ i ≤ j from not_le.2 h], prod_eq_one fun j _ => by
    simp [row, PowerSeries.coeff_X_pow_mul', map_prod, G1]] at this
  rw [schurFunction, if_pos an0, show CoefficientDeterminant (row z) 0 = _ from Eq.trans (congrArg Matrix.det (Matrix.ext fun j i => by simp)) this]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := N))) with h | h <;> simp [h]

theorem fd_bd {N : ℕ} {Q : ℝ} (hQ : 2 ≤ Q) {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ ≤ Q) (l : Fin N → ℕ) :
    ‖CoefficientDeterminant (row z) l‖ ≤ Q ^ (3 * N ^ 2 + 2 * N * ∑ j, l j) := by
  have Q1 : 1 ≤ Q := by linarith
  have h := Matrix.det_le (A := Matrix.of fun j i : Fin N => (row z i).coeff (l j + j.rev)) (abv := NormedField.toAbsoluteValue ℂ)
    (x := Q ^ (2 * (∑ j, l j + N))) fun j i => by
      show ‖(row z i).coeff (l j + j.rev)‖ ≤ _
      refine (row_bd hQ hz _ i).trans ?_
      rw [← pow_mul]
      refine pow_le_pow_right₀ Q1 (Nat.mul_le_mul_left 2 (Nat.add_le_add (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ j)) ?_))
      exact j.rev.2.le
  refine (show ‖CoefficientDeterminant (row z) l‖ ≤ _ from h).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul, ← pow_mul]
  have f1 : (N.factorial : ℝ) ≤ Q ^ (N * N) := by
    calc (N.factorial : ℝ) ≤ ((N ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ (((2 ^ N) ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_left Nat.lt_two_pow_self.le N
      _ = (2 : ℝ) ^ (N * N) := by push_cast; rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hQ _
  calc _ ≤ Q ^ (N * N) * Q ^ (2 * (∑ j, l j + N) * N) := mul_le_mul_of_nonneg_right f1 (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; ring

theorem main : GeneralLinearForms.EigenvectorFromZeros.PieriFunctionUniformBound := by
  intro n
  refine ⟨3 * n ^ 2 + 2 * n, fun Q a s hQ ha p s0 l hl => ?_⟩
  have Q1 : 1 ≤ Q := by linarith
  by_cases an : Antitone l
  swap
  · rw [p.zero l an, norm_zero]; positivity
  by_cases l0 : l = 0
  · rw [l0, s0]; simp
  obtain ⟨f, hb, hf⟩ := ex_f' Q (by linarith) a n p.card.le ha
  have g1 : Gen (LinearFactorProduct₂ a) (fun μ : Fin n → ℕ => (schurFunction (N := n) f 0)⁻¹ * schurFunction f μ) := (hf ▸ Gen_sch_formula (N := n) f).smul _
  have n0 : schurFunction (N := n) f 0 ≠ 0 := schurFunction_zero f
  have e := congrFun ((generated_pad_of_pieri le_rfl p).uq g1 (by rw [pad_apply_zero, s0, inv_mul_cancel₀ n0])) fun j => (l j).toNat
  have el : (fun i : Fin n => (((l (i.castLE le_rfl)).toNat : ℕ) : ℤ)) = l := funext fun i => Int.toNat_of_nonneg (hl i)
  rw [pd, if_pos fun j d => absurd j.2 d.not_gt, el] at e
  rw [e, norm_mul, norm_inv, norm_schur_zero, inv_one, one_mul, schurFunction]
  have sm : ∑ j, (l j).toNat = ∑ j, (l j).natAbs := sum_congr rfl fun j _ => by have := hl j; simp only [Pi.zero_apply] at this; omega
  have pos : 1 ≤ ∑ j, (l j).natAbs := by
    by_contra h
    have h' : ∑ j, (l j).natAbs = 0 := by omega
    exact l0 (funext fun j => Int.natAbs_eq_zero.1 ((sum_eq_zero_iff.1 h') j (mem_univ j)))
  split_ifs
  · refine (fd_bd hQ hb _).trans (pow_le_pow_right₀ Q1 ?_)
    rw [sm]
    nlinarith [Nat.zero_le (n ^ 2)]
  · rw [norm_zero]; positivity

end GeneralLinearForms.Proofs₂.PolynomialUniformBound

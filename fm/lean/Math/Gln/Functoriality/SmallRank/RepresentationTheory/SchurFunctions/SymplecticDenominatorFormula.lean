import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
import Mathlib.LinearAlgebra.Vandermonde
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer
theorem norm_completeHomogeneous_le (N : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) : ∀ (y : Fin N → ℂ), (∀ i, ‖y i‖ ≤ τ) → ∀ k : ℕ,
    ‖CompleteHomogeneousEval y k‖ ≤ ((k : ℝ) + 1) ^ N * τ ^ k := by
  induction N with
  | zero =>
    intro y _ k
    cases k with
    | zero => simp [completeHomogeneous_zero₂]
    | succ k => simpa [CompleteHomogeneousEval] using pow_nonneg h0 _
  | succ N ih =>
    intro y hy k
    induction k with
    | zero => simp [completeHomogeneous_zero₂]
    | succ k ik =>
      rw [completeHomogeneous_succ]
      refine (norm_add_le _ _).trans ?_
      have a : ‖y 0 * CompleteHomogeneousEval y k‖ ≤ τ * (((k : ℝ) + 1) ^ (N + 1) * τ ^ k) := by
        rw [norm_mul]; exact mul_le_mul (hy 0) ik (norm_nonneg _) h0
      have b := ih (fun i => y i.succ) (fun i => hy _) (k + 1)
      have c : ((k : ℝ) + 1) ^ N ≤ ((k : ℝ) + 1 + 1) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      have d : 0 ≤ τ ^ (k + 1) * ((k : ℝ) + 1) := by positivity
      push_cast at b ⊢
      have := mul_le_mul_of_nonneg_left c d
      simp only [pow_succ] at *
      nlinarith
theorem norm_completeHomogeneous_le₂ {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ℝ} (h0 : 0 ≤ τ) (y : ι → ℂ) (h : ∀ i, ‖y i‖ ≤ τ) (k : ℕ) :
    ‖CompleteHomogeneousEval y k‖ ≤ ((k : ℝ) + 1) ^ Fintype.card ι * τ ^ k := by
  rw [← completeHomogeneous_comp_equiv (Fintype.equivFin ι).symm]; exact norm_completeHomogeneous_le _ h0 _ (fun i => h _) k
theorem summable_add_one_pow_mul_geometric (N : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h : r < 1) : Summable fun k : ℕ => ((k : ℝ) + 1) ^ N * r ^ k := by
  rcases h0.eq_or_lt with rfl | h0
  · exact (summable_nat_add_iff 1).1 (by simp)
  have := ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one N (r := r)
    (by rwa [Real.norm_of_nonneg h0.le]))).mul_left r⁻¹
  refine this.congr fun k => ?_
  push_cast; rw [pow_succ r]; field_simp
theorem hc_geo (N : ℕ) {τ ρ : ℝ} (h0 : 0 ≤ τ) (h : τ < ρ) : ∃ C, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (y : ι → ℂ), Fintype.card ι = N → (∀ i, ‖y i‖ ≤ τ) → ∀ k : ℤ, ‖hc y k‖ ≤ C * ρ ^ k := by
  have p : 0 < ρ := h0.trans_lt h
  obtain ⟨C, hC⟩ := (summable_add_one_pow_mul_geometric N (div_nonneg h0 p.le) ((div_lt_one p).2 h)).tendsto_atTop_zero.bddAbove_range
  have C0 : 0 ≤ C := le_trans (by positivity) (hC ⟨0, rfl⟩)
  refine ⟨C, C0, fun y e hy k => ?_⟩
  rw [hc_eq]
  split_ifs with hk
  · lift k to ℕ using hk
    refine (norm_completeHomogeneous_le₂ h0 y hy _).trans ?_
    have := mul_le_mul_of_nonneg_right (hC ⟨k, rfl⟩) (pow_pos p k).le
    simp only [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_pos p k).ne'] at this
    simpa [e] using this
  · simpa using mul_nonneg C0 (zpow_pos p k).le
theorem summable_norm_completeHomogeneous {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → ℂ} {x : ℂ} (h : ∀ a, ‖t a * x‖ < 1) :
    Summable fun k => ‖CompleteHomogeneousEval t k * x ^ k‖ := by
  have h1 : ‖t‖ * ‖x‖ < 1 := by
    have := (pi_norm_lt_iff one_pos).2 (show ∀ a, ‖(x • t) a‖ < 1 from fun a => by simpa [mul_comm] using h a)
    rwa [norm_smul, mul_comm] at this
  refine (summable_add_one_pow_mul_geometric (Fintype.card ι) (by positivity) h1).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_completeHomogeneous_le₂ (norm_nonneg _) t (norm_le_pi_norm t) k) (by positivity)
theorem completeHomogeneous_generatingFunction (N : ℕ) (x : ℂ) : ∀ t : Fin N → ℂ, (∀ a, ‖t a * x‖ < 1) →
    (∑' k, CompleteHomogeneousEval t k * x ^ k) * ∏ a, (1 - t a * x) = 1 := by
  induction N with
  | zero =>
    intro t h
    rw [(summable_norm_completeHomogeneous h).of_norm.tsum_eq_zero_add]
    rw [completeHomogeneous_zero₂]; simp [CompleteHomogeneousEval]
  | succ N ih =>
    intro t h
    have s1 := (summable_norm_completeHomogeneous h).of_norm
    have s2 := (summable_norm_completeHomogeneous (t := fun i : Fin N => t i.succ) fun a => h _).of_norm
    have e1 := s1.tsum_eq_zero_add
    have e2 := s2.tsum_eq_zero_add
    have e3 : ∑' k, CompleteHomogeneousEval t (k + 1) * x ^ (k + 1) = t 0 * x * ∑' k, CompleteHomogeneousEval t k * x ^ k +
        ∑' k, CompleteHomogeneousEval (fun i : Fin N => t i.succ) (k + 1) * x ^ (k + 1) := by
      rw [← tsum_mul_left, ← (s1.mul_left _).tsum_add ((summable_nat_add_iff 1).2 s2)]
      exact tsum_congr fun k => by rw [completeHomogeneous_succ]; ring
    have := ih (fun i => t i.succ) fun a => h _
    simp only [completeHomogeneous_zero₂] at e1 e2
    rw [Fin.prod_univ_succ]
    linear_combination (∏ i : Fin N, (1 - t i.succ * x)) * (e1 + e3 - e2) + this
theorem hc_sum {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → ℂ} {x : ℂ} (h : ∀ a, ‖t a * x‖ < 1) (s : ℕ) :
    (Summable fun l : ℕ => ‖x ^ l * hc t (l - s)‖) ∧
    (∑' l : ℕ, x ^ l * hc t (l - s)) * ∏ a, (1 - t a * x) = x ^ s := by
  have e : ∀ l : ℕ, x ^ (l + s) * hc t ((l + s : ℕ) - s) = x ^ s * (CompleteHomogeneousEval t l * x ^ l) := fun l => by
    rw [hc_eq, if_pos (by omega), show ((l + s : ℕ) - s : ℤ).toNat = l by omega]; ring
  have s1 : Summable fun l : ℕ => ‖x ^ l * hc t (l - s)‖ := (summable_nat_add_iff s).1 (by
    simp only [e, norm_mul (x ^ s)]; exact (summable_norm_completeHomogeneous h).mul_left _)
  refine ⟨s1, ?_⟩
  rw [← s1.of_norm.sum_add_tsum_nat_add s, sum_eq_zero fun l hl => by
    rw [hc_eq, if_neg (by have := mem_range.1 hl; omega), mul_zero], zero_add]
  simp only [e]
  have := completeHomogeneous_generatingFunction _ x (t ∘ (Fintype.equivFin ι).symm) fun a => h _
  simp only [completeHomogeneous_comp_equiv, Function.comp] at this
  rw [(Fintype.equivFin ι).symm.prod_comp fun a => 1 - t a * x] at this
  rw [tsum_mul_left, mul_assoc, this, mul_one]
theorem sum_pi (n : ℕ) : ∀ f : Fin n → ℕ → ℂ, (∀ k, Summable fun l => ‖f k l‖) →
    (Summable fun l : Fin n → ℕ => ‖∏ k, f k (l k)‖) ∧ ∑' l : Fin n → ℕ, ∏ k, f k (l k) = ∏ k, ∑' l, f k l := by
  induction n with
  | zero => intro f _; exact ⟨Summable.of_finite, by simp⟩
  | succ n ih =>
    intro f hf
    obtain ⟨a, b⟩ := ih (fun k => f k.succ) fun k => hf _
    refine ⟨(Fin.consEquiv fun _ => ℕ).summable_iff.1 (((hf 0).mul_norm a).congr fun p => ?_), ?_⟩
    · simp [Fin.prod_univ_succ, Fin.consEquiv]
    · rw [Fin.prod_univ_succ, ← b, tsum_mul_tsum_of_summable_norm (hf 0) a, ← (Fin.consEquiv fun _ => ℕ).tsum_eq]
      exact tsum_congr fun p => by simp [Fin.prod_univ_succ, Fin.consEquiv]
open Polynomial in
def ChebyshevMonicU : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X
  | j + 2 => X * ChebyshevMonicU (j + 1) - ChebyshevMonicU j
open Polynomial in
theorem UU_monic_and_natDegree (j : ℕ) : (ChebyshevMonicU j).Monic ∧ (ChebyshevMonicU j).natDegree = j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [ChebyshevMonicU]
  | one => simp [ChebyshevMonicU]
  | more j a b =>
    have m := monic_X.mul b.1
    have d : (X * ChebyshevMonicU (j + 1)).natDegree = j + 2 := by rw [natDegree_X_mul b.1.ne_zero, b.2]
    have l : (ChebyshevMonicU j).natDegree < (X * ChebyshevMonicU (j + 1)).natDegree := by omega
    exact ⟨m.sub_of_left (degree_lt_degree l), (natDegree_sub_eq_left_of_natDegree_lt l).trans d⟩
theorem UU_eval_add_inv {y : ℂ} (h : y ≠ 0) (j : ℕ) :
    (y⁻¹ - y) * (ChebyshevMonicU j).eval (y + y⁻¹) = y⁻¹ ^ (j + 1) - y ^ (j + 1) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [ChebyshevMonicU]
  | one => simp [ChebyshevMonicU]; ring
  | more j a b =>
    have := mul_inv_cancel₀ h
    simp only [ChebyshevMonicU, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, pow_succ] at *
    linear_combination (y + y⁻¹) * b - a + (y⁻¹ ^ j * y⁻¹ - y ^ j * y) * this
theorem denomC {n : ℕ} {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) :
    (Matrix.of fun k j : Fin n => y k ^ (n - 1 - j) - y k ^ (n + 1 + j)).det =
      alt (fun i => (n : ℤ) - 1 - i) y * ∏ i, ∏ j ∈ Ici i, (1 - y i * y j) := by
  have e1 : (Matrix.of fun k j : Fin n => y k ^ (n - 1 - j) - y k ^ (n + 1 + j)) = Matrix.of fun k j =>
      (y k ^ (n - 1) * (1 - y k * y k)) * (Matrix.of fun k j : Fin n => (ChebyshevMonicU j).eval (y k + (y k)⁻¹)) k j := by
    ext k j
    have := UU_eval_add_inv (h0 k) j
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + j := ⟨n - 1 - j, by have := j.2; omega⟩
    have i := mul_inv_cancel₀ (h0 k)
    have i2 : y k ^ (j + 1 : ℕ) * (y k)⁻¹ ^ (j + 1 : ℕ) = 1 := by rw [← mul_pow, i, one_pow]
    rw [of_apply, of_apply, of_apply, show n + 1 + j = m + j + j + 2 by have := j.2; omega, hm, Nat.add_sub_cancel]
    simp only [pow_succ, pow_add] at *
    linear_combination -(y k ^ m * y k ^ (j : ℕ) * y k) * this - y k ^ m * i2 +
      y k ^ m * y k ^ (j : ℕ) * (ChebyshevMonicU j).eval (y k + (y k)⁻¹) * i
  have e2 : alt (fun i => (n : ℤ) - 1 - i) y = ∏ i, ∏ j ∈ Ioi i, (y i - y j) := by
    have := det_projVandermonde (fun _ => 1) y
    simp only [one_mul] at this
    rw [← this, alt, ← det_transpose]
    congr 1; ext i j
    have := j.2
    rw [projVandermonde_apply, one_pow, one_mul, transpose_apply, of_apply, ← zpow_natCast, Fin.val_rev]
    congr 1; omega
  have e3 : ∏ i, ∏ j ∈ Ioi i, (y i * y j) = ∏ i, y i ^ (n - 1) := by
    simp only [prod_mul_distrib]
    rw [prod_comm' (s := univ) (t := fun i => Ioi i) (t' := univ) (s' := fun j => Iio j) (f := fun _ j => y j)
      (by simp), ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := i.2
    rw [prod_const, prod_const, ← pow_add, Fin.card_Ioi, Fin.card_Iio]; congr 1; omega
  rw [e1, det_mul_column, ← det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j : Fin n => ChebyshevMonicU j)
    (fun j => (UU_monic_and_natDegree j).2) fun j => (UU_monic_and_natDegree j).1, det_vandermonde, e2, prod_mul_distrib, ← e3]
  simp only [← mul_prod_Ioi_eq_prod_Ici, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_comm _ (1 - y i * y i), mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have := h0 i; have := h0 j
  field_simp; ring
end WhittakerFunctionals

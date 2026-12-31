import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.InterpolationInequality
import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedCoefficients_end
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ReductionTheory GeneralLinearForms.BoundedCoefficients

theorem geo {r ρ A C : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (h : ∀ j : ℕ, r ^ j * A ≤ C * ρ ^ j) : r ≤ ρ := by
  by_contra hn
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C / A) ((one_lt_div hρ).2 (not_le.1 hn))
  rw [div_pow, div_lt_div_iff₀ hA (pow_pos hρ j)] at hj
  exact absurd (h j) (not_le.2 hj)

theorem lim {Q c A N s δ : ℝ} (hQ : 0 < Q) (hA : 0 < A) (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ j : ℕ, c ^ j * A ≤ C * (Q ^ (N - N / 2 * (1 - ε) + s * (δ + ε))) ^ j) :
    c ≤ Q ^ (N / 2 + s * δ) := by
  have hc : Continuous fun ε : ℝ => Q ^ (N - N / 2 * (1 - ε) + s * (δ + ε)) := continuous_const.rpow (by fun_prop) fun _ => Or.inl hQ.ne'
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [show N - N / 2 * (1 - 0) + s * (δ + 0) = N / 2 + s * δ by ring] at this
  refine ge_of_tendsto this ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  obtain ⟨C, hC⟩ := h ε hε.1 hε.2
  exact geo (Real.rpow_pos_of_pos hQ _) hA hC

theorem card_blk {n i : ℕ} (h : i ≤ n) : Fintype.card (Blk n i) = i * (n - i) := by
  have e : Blk n i ≃ Fin i × Fin (n - i) :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2 - i, by have := p.1.2.2; have := p.2.2; omega⟩)
      invFun := fun p => ⟨(⟨p.1, by have := p.1.2; omega⟩, ⟨p.2 + i, by have := p.2.2; omega⟩), p.1.2, by simp⟩
      left_inv := fun p => by have := p.2.2; ext <;> simp; omega
      right_inv := fun p => by ext <;> simp }
  rw [Fintype.card_congr e]; simp

theorem blockScalar_mul_blockUnipotent {R : Type} [CommRing R] {n i : ℕ} (z : Rˣ) (b : Blk n i → R) : blockScalarDiagonal i z * uni b = uni (fun p => z.val * b p) * blockScalarDiagonal i z := by
  have uv : ∀ (x : Blk n i → R) (a b : Fin n), (uni x).val a b = (if a = b then 1 else 0) + if h : a.val < i ∧ i ≤ b.val then x ⟨(a, b), h⟩ else 0 := fun x a b => by
    show (1 + blk x) a b = _
    rw [Matrix.add_apply, one_apply, blk, of_apply]
  refine Units.ext (Matrix.ext fun a c => ?_)
  show (Matrix.diagonal _ * (uni b).val : Matrix (Fin n) (Fin n) _) a c = ((uni fun p => z.val * b p).val * Matrix.diagonal _ : Matrix (Fin n) (Fin n) _) a c
  rw [diagonal_mul, mul_diagonal, uv, uv]
  by_cases h : a.val < i ∧ i ≤ c.val
  · have : a ≠ c := fun e => by subst e; omega
    simp [h, this, not_lt.2 h.2]
  · by_cases h' : a = c
    · subst h'; simp [h]
    · simp [h, h']

variable {K : Type} [NormedField K] {n m i : ℕ}
def td (n i : ℕ) (z : Kˣ) (a : Fin n) : Kˣ := if a.val < i then z else 1

theorem dh_td_eq_norm_rpow (hi : i ≤ n) (z : Kˣ) : dh (td n i z) = ‖z.val‖ ^ (((i * (n - i) : ℕ) : ℝ) / 2) := by
  have p : 0 < ‖z.val‖ := norm_pos_iff.2 z.ne_zero
  have e : ∀ a : Fin n, ‖(td n i z a).val‖ ^ (((n : ℝ) - 1) / 2 - a.val) = ‖z.val‖ ^ (if a.val < i then ((n : ℝ) - 1) / 2 - a.val else 0) := fun a => by
    unfold td; split_ifs <;> simp
  simp only [dh, e]
  rw [← Real.rpow_sum_of_pos p, Fin.sum_univ_eq_sum_range (fun a => if a < i then ((n : ℝ) - 1) / 2 - a else 0) n, ← Finset.sum_filter,
    show (Finset.range n).filter (· < i) = Finset.range i by ext; simp; omega, Nat.cast_mul, Nat.cast_sub hi]
  congr 1
  clear e hi
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem dh_td_inv_rev_eq_norm_rpow (hi : i ≤ n) (z : Kˣ) : dh (td n i z⁻¹ ∘ Fin.revPerm) = ‖z.val‖ ^ (((i * (n - i) : ℕ) : ℝ) / 2) := by
  have := ModulusCharacterReversal.dh_comp_rev_mul_self (td n i z⁻¹)
  rw [dh_td_eq_norm_rpow hi, Units.val_inv_eq_inv_val, norm_inv, Real.inv_rpow (norm_nonneg _), mul_inv_eq_one₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 z.ne_zero) _).ne'] at this
  exact this

theorem nd_dg_td_le (hi : i ≤ m + 1) (z : Kˣ) {B : ℝ} (h1 : 1 ≤ B) (h2 : ‖z.val‖ ≤ B) : nd (dg (td (m + 1) i z)) ≤ (((m + 1 : ℕ) : ℝ) * (m + 1 : ℕ)) ^ (m + 1) * (B ^ (m + 1) / ‖z.val‖ ^ i) := by
  have e : ‖(dg (td (m + 1) i z)).val.det‖ = ‖z.val‖ ^ i := by
    rw [BruhatCellMinorBound.det_dg_eq_prod, norm_prod]
    simp only [td, apply_ite (fun u : Kˣ => ‖u.val‖), Units.val_one, norm_one]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fin.card_filter_val_lt, min_eq_right hi]
  have e2 : ∀ a b, ‖(dg (td (m + 1) i z)).val a b‖ ≤ B := fun a b => by
    rw [ModulusCharacterTriangular.diagonalUnit_val₉, diagonal_apply]
    unfold td
    split_ifs
    · exact h2
    · simpa using h1
    · simp; linarith
  have e3 : ∑ a, ∑ b, ‖(dg (td (m + 1) i z)).val a b‖ ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) * B) :=
    (Finset.sum_le_sum (g := fun _ => ((m + 1 : ℕ) : ℝ) * B) fun a _ => (Finset.sum_le_sum (g := fun _ => B) fun b _ => e2 a b).trans (by simp)).trans (by simp)
  rw [nd, e, ← mul_div_assoc, ← mul_pow, mul_assoc]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) e3 _) (by positivity)

theorem ray {Ξ : GL (Fin (m + 1)) K → ℝ} (hΞ : HarishChandraFunctionProperties 1 Ξ) (a : GL (Fin (m + 1)) K → ℂ) {δ Q c A N s M : ℝ} (δ0 : 0 ≤ δ) (ha : ∀ σ, δ < σ → ∃ C : ℝ, ∀ h, ‖a h‖ ≤ C * (Ξ h * nd h ^ σ)) (hQ : 0 < Q) (hA : 0 < A)
    (t : ℕ → Fin (m + 1) → Kˣ) (π : Equiv.Perm (Fin (m + 1))) (h1 : ∀ j, dh (t j ∘ π) = (Q ^ (-(N / 2))) ^ j) (h2 : ∀ j, nd (dg (t j)) ≤ M * (Q ^ s) ^ j)
    (h3 : ∀ j : ℕ, c ^ j * A = (Q ^ N) ^ j * ‖a (dg (t j))‖) : c ≤ Q ^ (N / 2 + s * δ) := by
  refine lim hQ hA fun ε e0 e1 => ?_
  obtain ⟨C, hC⟩ := ha (δ + ε) (by linarith)
  obtain ⟨C', hC'⟩ := hΞ.tor (1 - ε) (by linarith) (by linarith)
  refine ⟨|C| * (|C'| * |M| ^ (δ + ε)), fun j => ?_⟩
  have n0 : 0 ≤ nd (dg (t j)) := by unfold nd; positivity
  have x0 := hΞ.pos (dg (t j))
  have b1 := (hC' (t j) π).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.rpow_nonneg (ModulusCharacterTriangular.torusModulus_pos _).le _))
  have b2 := Real.rpow_le_rpow n0 ((h2 j).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))) (show 0 ≤ δ + ε by linarith)
  have b3 := (hC _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg x0 (by positivity))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 (by positivity) (x0.trans b1)) (abs_nonneg C)))
  rw [h3]
  refine (mul_le_mul_of_nonneg_left b3 (by positivity)).trans (le_of_eq ?_)
  rw [h1, Real.mul_rpow (abs_nonneg M) (by positivity), ← Real.rpow_pow_comm (by positivity), ← Real.rpow_pow_comm (by positivity), ← Real.rpow_mul hQ.le, ← Real.rpow_mul hQ.le,
    Real.rpow_add hQ, sub_eq_add_neg N, Real.rpow_add hQ, Nat.cast_one, one_mul, neg_mul, mul_pow, mul_pow]
  ring

end GeneralLinearForms.Proofs₂.BoundedCoefficients_end

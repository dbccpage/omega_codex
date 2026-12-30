import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.IwahoriMatrices
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanFunctional

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriFactorisation₃
open GeneralLinearForms.Proofs₂.TypeSubgroup GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

def Lo (ρ : ℝ) (M : Matrix (Fin n) (Fin n) K) : Prop := ∀ a b, b < a → ‖M a b‖ ≤ ρ

structure Inv (ρ : ℝ) (p : ℕ) (M : Matrix (Fin n) (Fin n) K) : Prop where
  ig : IsIntegralMatrix₁₄ M
  lo : Lo ρ M
  dn : ∀ a, ‖M a a‖ = 1
  zr : ∀ a b : Fin n, a ≠ b → (p ≤ a.val ∨ p ≤ b.val) → M a b = 0

def E (e : Fin n) (x : Fin n → K) : Matrix (Fin n) (Fin n) K := of fun a b => if a < e ∧ b = e then x a else 0

def ux (e : Fin n) (x : Fin n → K) : GL (Fin n) K := uni (i := e.val) fun p => if p.1.2 = e then x p.1.1 else 0

theorem blk_E (e : Fin n) (x : Fin n → K) : blk (i := e.val) (fun p => if p.1.2 = e then x p.1.1 else 0) = E e x := by
  ext a b
  simp only [blk, E, of_apply]
  by_cases h : a < e ∧ b = e
  · rw [if_pos h, dif_pos ⟨h.1, by rw [h.2]⟩, if_pos h.2]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd ⟨h1.1, h2⟩ h
    · rfl
    · rfl

theorem eliminationUnit_val (e : Fin n) (x : Fin n → K) : (ux e x).val = 1 + E e x := by
  show 1 + blk _ = _; rw [blk_E]

theorem ux_inv_eq_one_sub (e : Fin n) (x : Fin n → K) : (ux e x).inv = 1 - E e x := by
  show 1 - blk _ = _; rw [blk_E]

theorem E_mul (e : Fin n) (x : Fin n → K) (M : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (E e x * M) a b = (if a < e then x a else 0) * M e b := by
  rw [mul_apply, Finset.sum_eq_single e]
  · simp [E]
  · intro c _ hc; simp [E, hc]
  · simp

theorem mul_E (e : Fin n) (r : Fin n → K) (M : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (M * (E e r)ᵀ) a b = M a e * (if b < e then r b else 0) := by
  rw [mul_apply, Finset.sum_eq_single e]
  · simp [E]
  · intro c _ hc; simp [E, hc]
  · simp

theorem ent (e : Fin n) (x r : Fin n → K) (M : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    ((ux e x).inv * M * (ux e r).invᵀ) a b =
      M a b - (if a < e then x a else 0) * M e b - (M a e - (if a < e then x a else 0) * M e e) * (if b < e then r b else 0) := by
  rw [ux_inv_eq_one_sub, ux_inv_eq_one_sub, transpose_sub, transpose_one, mul_sub, mul_one, Matrix.sub_apply, mul_E, sub_mul, one_mul,
    Matrix.sub_apply, Matrix.sub_apply, E_mul, E_mul]

theorem norm_add_le_of_le_ultrametric₆ {ρ : ℝ} {x y : K} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) : ‖x + y‖ ≤ ρ :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le_of_le_ultrametric₃ {ρ : ℝ} {x y : K} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) : ‖x - y‖ ≤ ρ := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le_ultrametric₆ hx (by rwa [norm_neg])

theorem lo_mul {ρ : ℝ} (h0 : 0 ≤ ρ) {y z : Matrix (Fin n) (Fin n) K} (hy : IsIntegralMatrix₁₄ y) (hyl : Lo ρ y) (hz : IsIntegralMatrix₁₄ z) (hzl : Lo ρ z) :
    Lo ρ (y * z) := fun a b hab => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun c _ => ?_
  rw [norm_mul]
  rcases lt_or_ge b c with h | h
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hy _ _)).trans (hzl _ _ h)
  · exact (mul_le_of_le_one_right (norm_nonneg _) (hz _ _)).trans (hyl _ _ (lt_of_le_of_lt h hab))

theorem norm_eliminationMatrix_entry_le {e : Fin n} {x : Fin n → K} {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ∀ a, ‖x a‖ ≤ ρ) (a b : Fin n) : ‖E e x a b‖ ≤ ρ := by
  simp only [E, of_apply]
  split_ifs
  · exact h a
  · simpa using h0

theorem E_low (e : Fin n) (x : Fin n → K) {a b : Fin n} (h : b ≤ a) : E e x a b = 0 := by
  simp only [E, of_apply]
  rw [if_neg]
  rintro ⟨h1, rfl⟩
  exact absurd h1 (not_lt.2 h)

end GeneralLinearForms.Proofs₂.IwahoriFactorisation₃

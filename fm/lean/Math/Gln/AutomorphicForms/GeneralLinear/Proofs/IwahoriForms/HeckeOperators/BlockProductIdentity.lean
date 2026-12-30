import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ResidueField

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorCommutation₃

variable {K : Type} [Field K] {n : ℕ}

def sc (i : ℕ) (τ : Kˣ) {j : ℕ} (γ : Blk n j → K) : Blk n j → K := fun p =>
  (if p.1.1.val < i then (τ : K) else 1) * γ p * (if p.1.2.val < i then (↑τ⁻¹ : K) else 1)

theorem blk_of {i : ℕ} (x : Blk n i → K) {a e : Fin n} (h : a.val < i ∧ i ≤ e.val) : blk x a e = x ⟨(a, e), h⟩ := by
  simp [blk, h]

theorem blk_not {i : ℕ} (x : Blk n i → K) {a e : Fin n} (h : ¬ (a.val < i ∧ i ≤ e.val)) : blk x a e = 0 := by
  simp only [blk, of_apply, dif_neg h]

theorem blk_add {i : ℕ} (x y : Blk n i → K) : blk (x + y) = blk x + blk y := by
  ext a e
  by_cases h : a.val < i ∧ i ≤ e.val
  · simp [blk_of _ h]
  · simp [blk_not _ h]

theorem partialDiagonal_mul_blockUnipotent (i : ℕ) (τ : Kˣ) {j : ℕ} (γ : Blk n j → K) :
    (blockScalarDiagonal i τ : GL (Fin n) K) * uni γ = uni (sc i τ γ) * blockScalarDiagonal i τ := by
  apply Units.ext
  show (diagonal _ : Matrix (Fin n) (Fin n) K) * (1 + blk γ) = (1 + blk (sc i τ γ)) * (diagonal _ : Matrix _ _ K)
  ext a e
  rw [diagonal_mul, mul_diagonal, Matrix.add_apply, Matrix.add_apply]
  by_cases h : a.val < j ∧ j ≤ e.val
  · have hae : a ≠ e := by rintro rfl; omega
    rw [blk_of _ h, blk_of _ h, one_apply_ne hae]
    simp only [sc, zero_add]
    split_ifs <;> simp [mul_assoc]
  · rw [blk_not _ h, blk_not _ h]
    by_cases hae : a = e
    · subst hae; simp
    · simp [one_apply_ne hae]

theorem uni_add {i : ℕ} (x y : Blk n i → K) : (uni x : GL (Fin n) K) * uni y = uni (x + y) := by
  apply Units.ext
  show (1 + blk x) * (1 + blk y) = 1 + blk (x + y)
  rw [blk_add, add_mul, mul_add, mul_add, blk_mul]; simp only [mul_one, one_mul, add_zero]; abel

theorem partialScalar_mul_comm (i j : ℕ) (s t : Kˣ) : (blockScalarDiagonal i s : GL (Fin n) K) * blockScalarDiagonal j t = blockScalarDiagonal j t * blockScalarDiagonal i s := by
  apply Units.ext
  show (diagonal _ : Matrix (Fin n) (Fin n) K) * diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext a; exact mul_comm _ _

theorem blk_mul' {i j : ℕ} (hij : i ≤ j) (x : Blk n j → K) (y : Blk n i → K) : blk x * blk y = 0 := by
  ext a e; rw [mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : c.val < i
  · rw [blk_not x (by omega), zero_mul]
  · rw [blk_not y (by omega), mul_zero]

def Z (i : ℕ) (τ : Kˣ) {j : ℕ} (β : Blk n i → K) (γ : Blk n j → K) : Matrix (Fin n) (Fin n) K :=
  blk β + blk (sc i τ γ) + blk β * blk (sc i τ γ)

theorem core {i j : ℕ} (hij : i ≤ j) (β ε : Blk n i → K) (γ γ' : Blk n j → K)
    (h : blk β + blk γ + blk β * blk γ = blk γ' + blk ε) : (uni β : GL (Fin n) K) * uni γ = uni γ' * uni ε := by
  apply Units.ext
  show (1 + blk β) * (1 + blk γ) = (1 + blk γ') * (1 + blk ε)
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, blk_mul' hij, one_mul, one_mul, mul_one, mul_one, one_mul,
    add_zero, add_assoc, add_assoc, ← add_assoc (blk γ), add_comm (blk γ), h]
  abel

theorem asm {i j : ℕ} (hij : i ≤ j) (τ : Kˣ) (β β' δ : Blk n i → K) (γ γ' : Blk n j → K)
    (h : Z i τ β γ = blk γ' + blk (sc j τ (β' + sc i τ δ))) :
    (uni β : GL (Fin n) K) * blockScalarDiagonal i τ * (uni γ * blockScalarDiagonal j τ) = uni γ' * blockScalarDiagonal j τ * (uni β' * blockScalarDiagonal i τ) * uni δ := by
  have e1 : (uni β : GL (Fin n) K) * blockScalarDiagonal i τ * (uni γ * blockScalarDiagonal j τ) = uni β * (blockScalarDiagonal i τ * uni γ) * blockScalarDiagonal j τ := by group
  have e2 : (uni γ' : GL (Fin n) K) * blockScalarDiagonal j τ * (uni β' * blockScalarDiagonal i τ) * uni δ = uni γ' * blockScalarDiagonal j τ * uni β' * (blockScalarDiagonal i τ * uni δ) := by group
  rw [e1, e2, partialDiagonal_mul_blockUnipotent, partialDiagonal_mul_blockUnipotent]
  have e3 : (uni γ' : GL (Fin n) K) * blockScalarDiagonal j τ * uni β' * (uni (sc i τ δ) * blockScalarDiagonal i τ)
      = uni γ' * (blockScalarDiagonal j τ * (uni β' * uni (sc i τ δ))) * blockScalarDiagonal i τ := by group
  rw [e3, uni_add, partialDiagonal_mul_blockUnipotent, ← mul_assoc, ← mul_assoc, core hij _ _ _ _ h, mul_assoc _ (blockScalarDiagonal i τ), mul_assoc _ (blockScalarDiagonal j τ), partialScalar_mul_comm]

end GeneralLinearForms.Proofs₂.IwahoriOperatorCommutation₃

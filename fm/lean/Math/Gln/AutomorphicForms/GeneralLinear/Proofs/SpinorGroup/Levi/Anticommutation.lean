import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

theorem lc_zero (γ : Fin n → SpinorMatrix R n) : lc γ 0 = 0 := by simp [lc]

theorem lc_add (γ : Fin n → SpinorMatrix R n) (x y : Fin n → R) : lc γ (x + y) = lc γ x + lc γ y := by
  simp [lc, add_smul, Finset.sum_add_distrib]

theorem mul_lc (A : SpinorMatrix R n) (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) :
    A * lc γ x = lc (fun i => A * γ i) x := by
  simp [lc, Finset.mul_sum]

theorem lc_mul (A : SpinorMatrix R n) (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) :
    lc γ x * A = lc (fun i => γ i * A) x := by
  simp [lc, Finset.sum_mul]

theorem lc_congr {γ δ : Fin n → SpinorMatrix R n} (h : ∀ i, γ i = δ i) (x : Fin n → R) : lc γ x = lc δ x := by
  simp [lc, h]

theorem lc_vecMul (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    lc γ (x ᵥ* M) = lc (fun j => lc γ (M j)) x := by
  simp only [lc, vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem lc_single (γ : Fin n → SpinorMatrix R n) (i : Fin n) : lc γ (Pi.single i 1) = γ i := by
  simp [lc, Pi.single_apply]

theorem lc_lc (γ : Fin n → SpinorMatrix R n) (x y : Fin n → R) :
    lc γ x * lc γ y = ∑ i, ∑ j, (x i * y j) • (γ i * γ j) := by
  simp only [lc, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]

theorem anti_mixed (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0) (x y : Fin n → R) :
    lc γ x * lc γ y + lc γ y * lc γ x = 0 := by
  rw [lc_lc, lc_lc, Finset.sum_comm (f := fun i j => (y i * x j) • (γ i * γ j)), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_comm (y j) (x i), ← smul_add, hγ i j, smul_zero]

theorem anti_sq (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0) (x : Fin n → R) :
    lc γ x * lc γ x = 0 := by
  have key : ∀ s : Finset (Fin n), (∑ i ∈ s, x i • γ i) * (∑ i ∈ s, x i • γ i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, add_mul, mul_add, mul_add, ih, add_zero, smul_mul_smul_comm, (hγ k k).2,
        smul_zero, zero_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (x i) (x k), ← smul_add, (hγ k i).1, smul_zero]
  exact key Finset.univ

theorem anti (γ : Fin n → SpinorMatrix R n) (hγ : ∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0)
    (M : Matrix (Fin n) (Fin n) R) :
    ∀ i j, lc γ (M i) * lc γ (M j) + lc γ (M j) * lc γ (M i) = 0 ∧ lc γ (M i) * lc γ (M i) = 0 :=
  fun i j => ⟨anti_mixed γ (fun a b => (hγ a b).1) (M i) (M j), anti_sq γ hγ (M i)⟩

theorem f_e (hr : Rel R n) (i : Fin n) (y : Fin n → R) :
    fM R i * lc (eM R) y = y i • (1 : SpinorMatrix R n) - lc (eM R) y * fM R i := by
  rw [mul_lc, lc_mul, eq_sub_iff_add_eq]
  simp only [lc, ← Finset.sum_add_distrib, ← smul_add]
  have : ∀ j, fM R i * eM R j + eM R j * fM R i = if j = i then 1 else 0 := by
    intro j; rw [add_comm]; exact hr.ef j i
  simp only [this, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end GeneralLinearForms.Proofs₂.SpinorLeviSubgroup

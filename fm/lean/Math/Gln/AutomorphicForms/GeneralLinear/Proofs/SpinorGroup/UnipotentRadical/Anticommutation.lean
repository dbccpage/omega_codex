import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

theorem alt_sum {M : Type} [AddCommGroup M] (g : Fin n → Fin n → M) (h0 : ∀ i, g i i = 0)
    (h1 : ∀ i j, g i j + g j i = 0) : ∑ i, ∑ j, g i j = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _; exact h1 p.1 p.2
  · rintro ⟨i, j⟩ _ hp he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact hp (h0 _)
  · intro p _; simp
  · intro p _; rfl

theorem lc_mul (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) (A : SpinorMatrix R n) : lc γ x * A = ∑ i, x i • (γ i * A) := by
  simp [lc, Finset.sum_mul]
theorem mul_lc (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) (A : SpinorMatrix R n) : A * lc γ x = ∑ i, x i • (A * γ i) := by
  simp [lc, Finset.mul_sum]
theorem lc_add (γ : Fin n → SpinorMatrix R n) (x y : Fin n → R) : lc γ (x + y) = lc γ x + lc γ y := by
  simp [lc, add_smul, Finset.sum_add_distrib]
theorem lc_sub (γ : Fin n → SpinorMatrix R n) (x y : Fin n → R) : lc γ (x - y) = lc γ x - lc γ y := by
  simp [lc, sub_smul, Finset.sum_sub_distrib]
theorem lc_smul (γ : Fin n → SpinorMatrix R n) (c : R) (x : Fin n → R) : lc γ (c • x) = c • lc γ x := by
  simp [lc, Finset.smul_sum, smul_smul]
theorem lc_zero (γ : Fin n → SpinorMatrix R n) : lc γ (0 : Fin n → R) = 0 := by
  simp [lc]
theorem lc_single (γ : Fin n → SpinorMatrix R n) (i : Fin n) : lc γ (Pi.single i (1 : R)) = γ i := by
  simp [lc, Pi.single_apply, ite_smul]

theorem anti_lc (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) (A : SpinorMatrix R n) (h : ∀ i, A * γ i = -(γ i * A)) :
    A * lc γ x = -(lc γ x * A) := by
  rw [mul_lc, lc_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h, smul_neg]

section
variable (H : Rel R n)
include H

theorem e_lc (j : Fin n) (s : Fin n → R) : eM R j * lc (eM R) s = -(lc (eM R) s * eM R j) :=
  anti_lc _ _ _ fun i => eq_neg_of_add_eq_zero_left (H.ee j i).1
theorem lc_lc (u s : Fin n → R) : lc (eM R) u * lc (eM R) s = -(lc (eM R) s * lc (eM R) u) :=
  anti_lc _ _ _ fun i => by rw [e_lc H, neg_neg]
theorem p_e (s : Fin n → R) : pM R n * lc (eM R) s = -(lc (eM R) s * pM R n) :=
  anti_lc _ _ _ fun i => (H.pm.2 i).1
theorem p_f (s : Fin n → R) : pM R n * lc (fM R) s = -(lc (fM R) s * pM R n) :=
  anti_lc _ _ _ fun i => (H.pm.2 i).2
theorem lc_sq (s : Fin n → R) : lc (eM R) s * lc (eM R) s = 0 := by
  have : lc (eM R) s * lc (eM R) s = ∑ i, ∑ j, (s i * s j) • (eM R i * eM R j) := by
    simp [lc, Finset.sum_mul_sum, smul_smul, mul_comm]
  rw [this]
  refine alt_sum _ (fun i => by rw [(H.ee i i).2, smul_zero]) fun i j => ?_
  rw [mul_comm (s j), ← smul_add, (H.ee i j).1, smul_zero]
theorem f_e (y : Fin n → R) (j : Fin n) : lc (fM R) y * eM R j = y j • 1 - eM R j * lc (fM R) y := by
  rw [lc_mul, mul_lc, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  have : ∀ i, y i • (fM R i * eM R j) + y i • (eM R j * fM R i) = if j = i then y i • (1 : SpinorMatrix R n) else 0 := by
    intro i
    rw [← smul_add, add_comm, H.ef j i, smul_ite, smul_zero]
  simp [this]
theorem f_lc (y s : Fin n → R) : lc (fM R) y * lc (eM R) s = (y ⬝ᵥ s) • 1 - lc (eM R) s * lc (fM R) y := by
  rw [mul_lc, lc_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  have : ∀ i, s i • (lc (fM R) y * eM R i) + s i • (eM R i * lc (fM R) y) = (y i * s i) • (1 : SpinorMatrix R n) := by
    intro i
    rw [f_e H, ← smul_add, sub_add_cancel, smul_smul, mul_comm]
  simp [this, dotProduct, Finset.sum_smul]
end

end GeneralLinearForms.Proofs₂.SpinorUnipotentRadical

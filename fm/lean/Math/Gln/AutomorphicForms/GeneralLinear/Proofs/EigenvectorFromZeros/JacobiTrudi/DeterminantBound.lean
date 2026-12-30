import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.JacobiTrudi.Uniqueness

open Finset Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacobiTrudiExpansion

variable {J : ℕ} {R : Type} [CommRing R]

def hz (t : ℕ → R) (J : ℕ) (n : ℤ) : R := if n < 0 then 0 else EigenvectorFromZeros.hs t J n.toNat

theorem hz_eq_zero_of_neg (t : ℕ → R) (n : ℤ) (h : n < 0) : hz t J n = 0 := if_pos h
theorem completeSymm_natCast (t : ℕ → R) (n : ℕ) : hz t J (n : ℤ) = EigenvectorFromZeros.hs t J n := by simp [hz]
theorem completeSymm_zero (t : ℕ → R) : hz t J 0 = 1 := by
  have := completeSymm_natCast (J := J) t 0
  rw [EigenvectorFromZeros.hs] at this
  simpa using this

theorem alternating_sum_mul_hz_eq_zero (t : ℕ → R) (h0 : t 0 = 1) (n : ℤ) (hn : 0 < n) :
    ∑ i ∈ Finset.range (J + 1), (-1) ^ i * t i * hz t J (n - (i : ℤ)) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = ((j + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  have a1 : ∀ i : ℕ, hz t J (((j + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) = if i ≤ j then EigenvectorFromZeros.hs t J (j - i) else 0 := by
    intro i
    split_ifs with h
    · have : ((j + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = ((j - i : ℕ) : ℤ) := by omega
      rw [this, completeSymm_natCast]
    · exact hz_eq_zero_of_neg _ _ (by omega)
  have a2 : EigenvectorFromZeros.hs t J (j + 1) = ∑ i ∈ Finset.range (j + 1), if i < J then (-1) ^ i * t (i + 1) * EigenvectorFromZeros.hs t J (j - i) else 0 := by
    rw [EigenvectorFromZeros.hs, Fin.sum_univ_eq_sum_range (fun i => if i < J then (-1) ^ i * t (i + 1) * EigenvectorFromZeros.hs t J (j - i) else 0) (j + 1)]
  rw [Finset.sum_range_succ']
  simp only [a1]
  have b1 : ∑ i ∈ Finset.range J, (-1) ^ (i + 1) * t (i + 1) * (if i ≤ j then EigenvectorFromZeros.hs t J (j - i) else 0) =
      -∑ i ∈ Finset.range J, if i ≤ j then (-1) ^ i * t (i + 1) * EigenvectorFromZeros.hs t J (j - i) else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have b2 : (Finset.range J).filter (fun i => i ≤ j) = (Finset.range (j + 1)).filter (fun i => i < J) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [b1, pow_zero, h0, Nat.cast_zero, sub_zero, completeSymm_natCast, a2, ← Finset.sum_filter, ← Finset.sum_filter, b2]
  ring

def JacobiTrudiDet (t : ℕ → R) (ν : Fin J → ℤ) : R := (Matrix.of fun a c : Fin J => hz t J (ν a - (a.val : ℤ) + (c.val : ℤ))).det

theorem Sd_zero (t : ℕ → R) : JacobiTrudiDet t (0 : Fin J → ℤ) = 1 := by
  unfold JacobiTrudiDet
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    simp only [Matrix.of_apply, Pi.zero_apply]
    rw [show (0 : ℤ) - (a.val : ℤ) + (a.val : ℤ) = 0 by ring, completeSymm_zero]
  · intro a c hac
    have : c.val < a.val := hac
    simp only [Matrix.of_apply, Pi.zero_apply]
    exact hz_eq_zero_of_neg _ _ (by omega)

theorem Sd_van (t : ℕ → R) (μ : Fin J → ℤ) (I : Finset (Fin J)) (ha : Antitone μ) (hn : ¬ Antitone (μ + ind I)) :
    JacobiTrudiDet t (μ + ind I) = 0 := by
  cases J with
  | zero => exact absurd (fun a => a.elim0) hn
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have h1 := ha (Fin.castSucc_lt_succ (i := i)).le
    have h2 : (μ + ind I) i.succ = (μ + ind I) i.castSucc + 1 := by
      simp only [Pi.add_apply, ind] at hi ⊢
      split_ifs at hi ⊢ <;> omega
    unfold JacobiTrudiDet
    refine Matrix.det_zero_of_row_eq (Fin.castSucc_lt_succ (i := i)).ne ?_
    funext c
    simp only [Matrix.of_apply, h2, Fin.val_succ, Fin.val_castSucc]
    congr 1
    push_cast; ring

section
variable (N : R → ℝ) (n0 : N 0 = 0) (nn : ∀ x, 0 ≤ N x) (na : ∀ x y, N (x + y) ≤ N x + N y) (ng : ∀ x, N (-x) = N x)
  (nmul : ∀ x y, N (x * y) ≤ N x * N y)

include nn nmul in
theorem N_prod {ι : Type} (s : Finset ι) (f : ι → R) : N (∏ i ∈ s, f i) ≤ N 1 * ∏ i ∈ s, N (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc _ ≤ N (f a) * N (∏ i ∈ s, f i) := nmul _ _
      _ ≤ N (f a) * (N 1 * ∏ i ∈ s, N (f i)) := mul_le_mul_of_nonneg_left ih (nn _)
      _ = _ := by ring

include n0 na in
theorem N_sum {ι : Type} (s : Finset ι) (f : ι → R) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [n0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (na _ _).trans (by linarith)

theorem zpow_sum' {ι : Type} (ρ : ℝ) (hρ : ρ ≠ 0) (s : Finset ι) (f : ι → ℤ) : ∏ i ∈ s, ρ ^ f i = ρ ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hρ]

include n0 nn na ng nmul in
theorem Sd_bd (t : ℕ → R) (K ρ : ℝ) (hρ : 0 < ρ) (hK : ∀ n : ℤ, N (hz t J n) ≤ K * ρ ^ n) (ν : Fin J → ℤ) :
    N (JacobiTrudiDet t ν) ≤ (J.factorial * (N 1 * K ^ J)) * ρ ^ ∑ i, ν i := by
  unfold JacobiTrudiDet
  rw [Matrix.det_apply]
  refine (N_sum N n0 na _ _).trans ?_
  have : ∀ σ : Equiv.Perm (Fin J), N (Equiv.Perm.sign σ • ∏ i, (Matrix.of fun a c : Fin J => hz t J (ν a - (a.val : ℤ) + (c.val : ℤ))) (σ i) i) ≤
      N 1 * K ^ J * ρ ^ ∑ i, ν i := by
    intro σ
    have e1 : ∀ x : R, N (Equiv.Perm.sign σ • x) = N x := by
      intro x
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
      · simp
      · simp [ng]
    rw [e1]
    refine (N_prod N nn nmul _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (nn _)
    calc _ ≤ ∏ i : Fin J, K * ρ ^ (ν (σ i) - ((σ i).val : ℤ) + (i.val : ℤ)) :=
          Finset.prod_le_prod₀ (fun i _ => nn _) fun i _ => hK _
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_sum' ρ hρ.ne']
        congr 2
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ ν, Equiv.sum_comp σ fun i : Fin J => (i.val : ℤ)]
        ring
  refine (Finset.sum_le_sum fun σ _ => this σ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring
end

end GeneralLinearForms.Proofs₂.JacobiTrudiExpansion

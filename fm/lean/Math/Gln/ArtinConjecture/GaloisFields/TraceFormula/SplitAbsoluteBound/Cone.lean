import Mathlib
set_option autoImplicit false
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitAbsoluteBound

theorem geo_int : ∑' a : ℤ, (2⁻¹ : ℝ≥0∞) ^ a.natAbs ≤ 4 := by
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
  have h1 : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ ((k : ℤ).natAbs) = 2 := by
    simp only [Int.natAbs_natCast]
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have h2 : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ ((-((k : ℤ) + 1)).natAbs) ≤ 2 := by
    calc ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ ((-((k : ℤ) + 1)).natAbs) ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          apply pow_le_pow_of_le_one (by simp) (by norm_num)
          omega
      _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  rw [h1]
  calc (2 : ℝ≥0∞) + _ ≤ 2 + 2 := by gcongr
    _ = 4 := by norm_num

theorem geo_pi : ∀ n : ℕ, ∑' μ : Fin n → ℤ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, (μ i).natAbs) ≤ 4 ^ n
  | 0 => by
    rw [tsum_eq_single (fun _ => 0) (fun b hb => (hb (Subsingleton.elim _ _)).elim)]
    simp
  | n + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq]
    rw [show (∑' c : ℤ × (Fin n → ℤ), (2⁻¹ : ℝ≥0∞) ^ ∑ i, ((Fin.consEquiv fun _ : Fin (n + 1) => ℤ) c i).natAbs) =
      ∑' (a : ℤ) (μ : Fin n → ℤ), (2⁻¹ : ℝ≥0∞) ^ ∑ i, ((Fin.consEquiv fun _ : Fin (n + 1) => ℤ) (a, μ) i).natAbs from
      ENNReal.tsum_prod (f := fun a μ => (2⁻¹ : ℝ≥0∞) ^ ∑ i, ((Fin.consEquiv fun _ : Fin (n + 1) => ℤ) (a, μ) i).natAbs)]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    calc (∑' a : ℤ, (2⁻¹ : ℝ≥0∞) ^ a.natAbs) * ∑' μ : Fin n → ℤ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, (μ i).natAbs)
        ≤ 4 * 4 ^ n := mul_le_mul' geo_int (geo_pi n)
      _ = 4 ^ n * 4 ^ 1 := by ring

theorem down {r' : ℕ} (μ : Fin (r' + 1) → ℤ) (c : ℕ) (h : ∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ j - c ≤ μ i) :
    ∀ d : ℕ, ∀ i : Fin (r' + 1), i.val + d = r' → μ (Fin.last r') - c * d ≤ μ i := by
  intro d
  induction d with
  | zero =>
    intro i hi
    have : i = Fin.last r' := Fin.ext (by simp [Fin.val_last]; omega)
    subst this; simp
  | succ d ih =>
    intro i hi
    have hj := ih ⟨i.val + 1, by omega⟩ (by simp; omega)
    have := h i ⟨i.val + 1, by omega⟩ rfl
    push_cast; nlinarith

theorem low {r' : ℕ} (μ : Fin (r' + 1) → ℤ) (c : ℕ) (h : ∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ j - c ≤ μ i)
    (i : Fin (r' + 1)) : μ (Fin.last r') - c * (r' + 1) ≤ μ i := by
  have := down μ c h (r' - i.val) i (by omega)
  have hi : ((r' - i.val : ℕ) : ℤ) ≤ r' + 1 := by omega
  have hc : (0 : ℤ) ≤ c := by positivity
  nlinarith

theorem abs_sum {r' : ℕ} (μ : Fin (r' + 1) → ℤ) (c : ℕ) (h : ∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ j - c ≤ μ i)
    (T : ℤ) (hT : 0 ≤ T) (hL : -μ (Fin.last r') ≤ T) :
    ((∑ i, (μ i).natAbs : ℕ) : ℤ) ≤ ∑ i, μ i + 2 * (r' + 1) * (T + c * (r' + 1)) := by
  push_cast
  have : ∀ i, |μ i| ≤ μ i + 2 * (T + c * (r' + 1)) := by
    intro i
    have := low μ c h i
    rcases abs_cases (μ i) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [nlinarith; nlinarith]
  calc ∑ i, |μ i| ≤ ∑ i, (μ i + 2 * (T + c * (r' + 1))) := Finset.sum_le_sum fun i _ => this i
    _ = ∑ i, μ i + 2 * (r' + 1) * (T + c * (r' + 1)) := by
      rw [Finset.sum_add_distrib]; simp; ring

def ConeInequalityConstant (r' N c₁ c₂ β : ℕ) : ℤ :=
  let n : ℤ := r' + 1
  let C0 : ℤ := n * β + N * n ^ 2 * (c₁ + c₂)
  let K1 : ℤ := 4 * (n + 1) * C0
  2 * n * (K1 + β + c₁ * n) + 2 * n * (K1 + β + c₂ * n)

theorem sum_low {r' : ℕ} (μ : Fin (r' + 1) → ℤ) (c : ℕ) (h : ∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ j - c ≤ μ i) :
    ((r' : ℤ) + 1) * (μ (Fin.last r') - c * (r' + 1)) ≤ ∑ i, μ i := by
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => low μ c h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

theorem cone_core (n N c₁ c₂ β S₁ S₂ L₁ L₂ : ℤ) (hn1 : 1 ≤ n) (hNn : 2 * n + 1 ≤ N)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hβ : 0 ≤ β)
    (b₁ : n * (L₁ - c₁ * n) ≤ S₁) (b₂ : n * (L₂ - c₂ * n) ≤ S₂)
    (g₁ : S₁ - S₂ ≤ N * L₁ + β) (g₂ : S₂ - S₁ ≤ N * L₂ + β) :
    let C0 := n * β + N * n ^ 2 * (c₁ + c₂)
    let K1 := 4 * (n + 1) * C0
    |S₁| + |S₂| ≤ (2 * n + 1) * (S₁ + S₂) + K1 ∧ -L₁ ≤ |S₁| + |S₂| + β ∧ -L₂ ≤ |S₁| + |S₂| + β := by
  intro C0 K1
  have hN0 : 0 ≤ N := by omega
  have p1 : 0 ≤ N * n ^ 2 * c₁ := by positivity
  have p2 : 0 ≤ N * n ^ 2 * c₂ := by positivity
  have p3 : 0 ≤ n * β := by positivity
  have hC0n : 0 ≤ C0 := by positivity
  have e₁ : (N - n) * S₁ + n * S₂ ≥ -C0 := by
    have t1 : N * (n * (L₁ - c₁ * n)) ≤ N * S₁ := mul_le_mul_of_nonneg_left b₁ hN0
    have t2 : n * (S₁ - S₂) ≤ n * (N * L₁ + β) := mul_le_mul_of_nonneg_left g₁ (by omega)
    have : C0 = n * β + N * n ^ 2 * c₁ + N * n ^ 2 * c₂ := by ring
    nlinarith
  have e₂ : (N - n) * S₂ + n * S₁ ≥ -C0 := by
    have t1 : N * (n * (L₂ - c₂ * n)) ≤ N * S₂ := mul_le_mul_of_nonneg_left b₂ hN0
    have t2 : n * (S₂ - S₁) ≤ n * (N * L₂ + β) := mul_le_mul_of_nonneg_left g₂ (by omega)
    have : C0 = n * β + N * n ^ 2 * c₁ + N * n ^ 2 * c₂ := by ring
    nlinarith
  have hK1 : 4 * C0 ≤ K1 := by show 4 * C0 ≤ 4 * (n + 1) * C0; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rcases le_or_gt 0 S₁ with h1 | h1 <;> rcases le_or_gt 0 S₂ with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]; nlinarith
    · rw [abs_of_nonneg h1, abs_of_neg h2]
      have : (N - n) * S₂ ≤ (n + 1) * S₂ := by nlinarith
      nlinarith
    · rw [abs_of_neg h1, abs_of_nonneg h2]
      have : (N - n) * S₁ ≤ (n + 1) * S₁ := by nlinarith
      nlinarith
    · rw [abs_of_neg h1, abs_of_neg h2]
      have : (N - n) * (S₁ + S₂) ≤ (n + 1) * (S₁ + S₂) := by nlinarith
      have : (2 * n + 1) * (S₁ + S₂) ≤ S₁ + S₂ := by nlinarith
      nlinarith
  · rcases le_or_gt 0 L₁ with h | h
    · have := abs_nonneg S₁; have := abs_nonneg S₂; linarith
    · have : N * L₁ ≤ L₁ := by nlinarith
      have := le_abs_self S₂; have := neg_abs_le S₁; linarith
  · rcases le_or_gt 0 L₂ with h | h
    · have := abs_nonneg S₁; have := abs_nonneg S₂; linarith
    · have : N * L₂ ≤ L₂ := by nlinarith
      have := le_abs_self S₁; have := neg_abs_le S₂; linarith

theorem cone (r' N c₁ c₂ β : ℕ) (hN : 2 * (r' + 1) < N) (μ₁ μ₂ : Fin (r' + 1) → ℤ)
    (h₁ : ∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ₁ j - c₁ ≤ μ₁ i)
    (h₂ : ∀ i j : Fin (r' + 1), j.val = i.val + 1 → μ₂ j - c₂ ≤ μ₂ i)
    (g₁ : ∑ i, μ₁ i - ∑ i, μ₂ i ≤ (N : ℤ) * μ₁ (Fin.last r') + β)
    (g₂ : ∑ i, μ₂ i - ∑ i, μ₁ i ≤ (N : ℤ) * μ₂ (Fin.last r') + β) :
    (((∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs : ℕ) : ℤ)) ≤
      (1 + 4 * (r' + 1) * (2 * (r' + 1) + 1)) * (∑ i, μ₁ i + ∑ i, μ₂ i) + ConeInequalityConstant r' N c₁ c₂ β := by
  have b₁ := sum_low μ₁ c₁ h₁
  have b₂ := sum_low μ₂ c₂ h₂
  obtain ⟨hA, hL₁, hL₂⟩ := cone_core ((r' : ℤ) + 1) N c₁ c₂ β _ _ _ _ (by omega) (by omega) (by positivity)
    (by positivity) (by positivity) b₁ b₂ g₁ g₂
  have a₁ := abs_sum μ₁ c₁ h₁ _ (by positivity) hL₁
  have a₂ := abs_sum μ₂ c₂ h₂ _ (by positivity) hL₂
  push_cast
  unfold ConeInequalityConstant
  simp only at hA ⊢
  generalize ∑ i, μ₁ i = S₁ at *
  generalize ∑ i, μ₂ i = S₂ at *
  have hn : (0 : ℤ) ≤ 2 * ((r' : ℤ) + 1) := by positivity
  have m1 := mul_le_mul_of_nonneg_left hA hn
  push_cast at a₁ a₂
  nlinarith

end ArtinGaloisProofs.SplitAbsoluteBound

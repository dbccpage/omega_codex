import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Trace
import Mathlib.Analysis.SpecificLimits.Basic

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
variable {K Γ : Type} [NormedField K] [IsUltrametricDist K] [Group Γ] [MulSemiringAction Γ K] {p : ℕ}

theorem norm_pow_smul_sub_telescope_le (hiso : ∀ (σ : Γ) (x : K), ‖σ • x‖ = ‖x‖) {γ : Γ} {u : K}
    (hu : ∀ σ : Γ, σ • u = u) (hu1 : ‖u‖ ≤ 1) (x : K) (N : ℕ) :
    ‖γ ^ N • x - u ^ N * x - ∑ i ∈ Finset.range N, γ ^ i • (γ • x - u * x)‖ ≤
      ‖u - 1‖ * ‖γ • x - u * x‖ := by
  induction N with
  | zero => simpa using mul_nonneg (norm_nonneg (u - 1)) (norm_nonneg (γ • x - u * x))
  | succ N ih =>
    have e1 : γ ^ N • (γ • x - u * x) = γ ^ (N + 1) • x - u * γ ^ N • x := by
      rw [smul_sub, smul_mul', hu, pow_succ, mul_smul]
    have hS : ‖∑ i ∈ Finset.range N, γ ^ i • (γ • x - u * x)‖ ≤ ‖γ • x - u * x‖ :=
      adm_sum_le (norm_nonneg _) (fun i => (hiso _ _).le) N
    rw [Finset.sum_range_succ, e1]
    generalize ∑ i ∈ Finset.range N, γ ^ i • (γ • x - u * x) = S at ih hS
    have e2 : γ ^ (N + 1) • x - u ^ (N + 1) * x - (S + (γ ^ (N + 1) • x - u * γ ^ N • x)) =
        u * (γ ^ N • x - u ^ N * x - S) + (u - 1) * S := by ring
    rw [e2]
    refine adm_add_le ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu1).trans ih
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hS (norm_nonneg _)

theorem adm_core (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hiso : ∀ (σ : Γ) (x : K), ‖σ • x‖ = ‖x‖)
    (hres : ∀ (σ : Γ) (z : K), ‖z‖ = 1 → ‖σ • z - z‖ < 1) {γ : Γ} {G : ℕ → Subgroup Γ}
    (hn : ∀ n : ℕ, (G n).Normal) (hN : ∀ n : ℕ, γ ^ p ^ n ∈ G n)
    (hc : ∀ n : ℕ, adm_Cos (γ ^ p ^ n) (G n) (G (n + 1))) {r : ℝ} (hr : r < 1)
    (hd : ∀ y ∈ adm_F K (G 0), ‖y‖ < 1 → ‖y‖ ≤ r) {u : K} (hu : ∀ σ : Γ, σ • u = u)
    (hu1 : ‖u‖ ≤ 1) {A : ℝ} (hA : 0 < A) (huA : ‖u - 1‖ * A < 1) (hne : ∀ n : ℕ, u ^ p ^ n - 1 ≠ 0)
    (hx : ∀ n : ℕ, ∃ x ∈ adm_F K (G n), x ≠ 0 ∧ ‖γ • x - u * x‖ ≤ A * (‖u ^ p ^ n - 1‖ * ‖x‖)) :
    False := by
  obtain ⟨q, hq0, hq1, hq⟩ := adm_trace hp hpK hiso hres hn hN hc hr hd
  obtain ⟨n, hqn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hA) hq1
  have hqA : q ^ n * A < 1 := by
    have := mul_lt_mul_of_pos_right hqn hA
    rwa [inv_mul_cancel₀ hA.ne'] at this
  obtain ⟨x, hxF, hx0, hxe⟩ := hx n
  have he : γ • x - u * x ∈ adm_F K (G n) :=
    sub_mem (adm_smul_mem (hn n) γ hxF) (mul_mem (adm_mem.2 fun σ _ => hu σ) hxF)
  have h1 := norm_pow_smul_sub_telescope_le hiso (γ := γ) hu hu1 x (p ^ n)
  have h2 := hq n _ he
  have hB : 0 < ‖u ^ p ^ n - 1‖ * ‖x‖ := mul_pos (norm_pos_iff.2 (hne n)) (norm_pos_iff.2 hx0)
  have key : ∀ b : ℝ, 0 ≤ b → b * A < 1 → b * ‖γ • x - u * x‖ < ‖u ^ p ^ n - 1‖ * ‖x‖ := by
    intro b hb hbA
    refine (mul_le_mul_of_nonneg_left hxe hb).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left hB hbA
  have h3 := adm_add_lt (h1.trans_lt (key _ (norm_nonneg _) huA))
    (h2.trans_lt (key _ (pow_nonneg hq0 n) hqA))
  rw [sub_add_cancel, adm_mem.1 hxF _ (hN n), ← one_sub_mul, norm_mul, norm_sub_rev] at h3
  exact lt_irrefl _ h3

end AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm

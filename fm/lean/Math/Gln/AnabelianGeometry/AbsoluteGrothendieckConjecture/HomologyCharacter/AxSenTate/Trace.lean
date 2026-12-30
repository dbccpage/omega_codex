import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.CyclicStep
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
variable {K Γ : Type} [NormedField K] [IsUltrametricDist K] [Group Γ] [MulSemiringAction Γ K] {p : ℕ}

theorem adm_pow_le (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hiso : ∀ (σ : Γ) (x : K), ‖σ • x‖ = ‖x‖) {γ : Γ} {G : Subgroup Γ} (hn : G.Normal) {a q : ℝ}
    (ha : 0 ≤ a) {j : ℕ} (haq : a ^ p ^ j ≤ q) (hq : (p : ℝ)⁻¹ ≤ q)
    (h : ∀ x ∈ adm_F K G, ‖γ • x - x‖ ≤ a * ‖x‖) {x : K} (hx : x ∈ adm_F K G) :
    ‖γ ^ p ^ j • x - x‖ ≤ q * ‖x‖ := by
  let s : Γ →* Module.End ℤ K := DistribMulAction.toModuleEnd ℤ K
  have hs : ∀ (σ : Γ) (y : K), s σ y = σ • y := fun _ _ => rfl
  have ht : ∀ y : K, (s γ - 1) y = γ • y - y := fun _ => rfl
  have h1 := adm_frob hp hpK (s γ - 1) (fun y => by
    rw [ht]; exact adm_sub_le (hiso _ _).le le_rfl) j x
  rw [sub_add_cancel, ← map_pow, hs] at h1
  have h2 : ∀ k : ℕ, ((s γ - 1) ^ k) x ∈ adm_F K G ∧ ‖((s γ - 1) ^ k) x‖ ≤ a ^ k * ‖x‖ := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ht]
      refine ⟨sub_mem (adm_smul_mem hn γ ih.1) ih.1, (h _ ih.1).trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 ha
  rw [← sub_add_cancel (γ ^ p ^ j • x - x) (((s γ - 1) ^ p ^ j) x)]
  exact adm_add_le (h1.trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
    ((h2 _).2.trans (mul_le_mul_of_nonneg_right haq (norm_nonneg _)))

theorem adm_step_le (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (hiso : ∀ (σ : Γ) (x : K), ‖σ • x‖ = ‖x‖)
    {δ : Γ} {x : K} {q : ℝ} (hq : (p : ℝ)⁻¹ ≤ q) (h : ‖δ • x - x‖ ≤ q * ‖x‖) :
    ‖∑ k ∈ Finset.range p, δ ^ k • x‖ ≤ q * ‖x‖ := by
  have h0 : 0 ≤ q * ‖x‖ := (norm_nonneg _).trans h
  have h1 : ∀ k : ℕ, ‖δ ^ k • x - x‖ ≤ q * ‖x‖ := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have e : δ ^ (k + 1) • x - x = δ • (δ ^ k • x - x) + (δ • x - x) := by
        rw [pow_succ', mul_smul, smul_sub]; ring
      rw [e]
      exact adm_add_le (by rwa [hiso]) h
  have e : ∑ k ∈ Finset.range p, δ ^ k • x = ∑ k ∈ Finset.range p, (δ ^ k • x - x) + (p : K) * x := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_add_cancel]
  rw [e]
  refine adm_add_le (adm_sum_le h0 h1 p) ?_
  rw [norm_mul, hpK]
  exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)

omit [IsUltrametricDist K] in
theorem adm_sum_mul (γ : Γ) (x : K) (a b : ℕ) : ∑ i ∈ Finset.range (a * b), γ ^ i • x =
    ∑ i ∈ Finset.range a, γ ^ i • ∑ k ∈ Finset.range b, (γ ^ a) ^ k • x := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ, smul_add, ← mul_smul, ← pow_mul, ← pow_add, add_comm (a * b) i]

theorem adm_cos_zero {γ : Γ} {G : ℕ → Subgroup Γ}
    (hc : ∀ n : ℕ, adm_Cos (γ ^ p ^ n) (G n) (G (n + 1))) (n : ℕ) : adm_Cos γ (G 0) (G n) := by
  intro σ hσ
  induction n with
  | zero => exact ⟨0, σ, hσ, by simp⟩
  | succ n ih =>
    obtain ⟨k, τ, hτ, rfl⟩ := ih
    obtain ⟨l, υ, hυ, rfl⟩ := hc n τ hτ
    exact ⟨k + p ^ n * l, υ, hυ, by rw [pow_add, pow_mul, mul_assoc]⟩

theorem adm_trace (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hiso : ∀ (σ : Γ) (x : K), ‖σ • x‖ = ‖x‖)
    (hres : ∀ (σ : Γ) (z : K), ‖z‖ = 1 → ‖σ • z - z‖ < 1) {γ : Γ} {G : ℕ → Subgroup Γ}
    (hn : ∀ n : ℕ, (G n).Normal) (hN : ∀ n : ℕ, γ ^ p ^ n ∈ G n)
    (hc : ∀ n : ℕ, adm_Cos (γ ^ p ^ n) (G n) (G (n + 1))) {r : ℝ} (hr : r < 1)
    (hd : ∀ y ∈ adm_F K (G 0), ‖y‖ < 1 → ‖y‖ ≤ r) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, ∀ x ∈ adm_F K (G n),
      ‖∑ i ∈ Finset.range (p ^ n), γ ^ i • x‖ ≤ q ^ n * ‖x‖ := by
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hpr : (p : ℝ)⁻¹ ≤ r := hpK ▸ hd (p : K) (natCast_mem _ p) (hpK ▸ hp1)
  have hr0 : 0 ≤ r := le_trans (by positivity) hpr
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ p = r :=
    ⟨r ^ ((p : ℝ)⁻¹), Real.rpow_nonneg hr0 _, Real.rpow_inv_natCast_pow hr0 hp.ne_zero⟩
  have hq1 : q < 1 := (pow_lt_one_iff_of_nonneg hq0 hp.ne_zero).1 (hq ▸ hr)
  have hpq : (p : ℝ)⁻¹ ≤ q := hpr.trans (hq ▸ pow_le_of_le_one hq0 hq1.le hp.ne_zero)
  refine ⟨q, hq0, hq1, fun n => ?_⟩
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ^ p ^ n = q :=
      ⟨q ^ (((p ^ n : ℕ) : ℝ)⁻¹), Real.rpow_nonneg hq0 _,
        Real.rpow_inv_natCast_pow hq0 (pow_ne_zero n hp.ne_zero)⟩
    have h1 := adm_pow_le hp hpK hiso (hn (n + 1)) ha0 ha.le hpq (fun y hy =>
      adm_move_le hp hpK hiso hres (hn (n + 1)) (adm_cos_zero hc (n + 1)) (hN (n + 1)) ha0
        (by rw [pow_succ p n, pow_mul, ha, hq]; exact hd) hy) hx
    have h2 := adm_step_le hpK hiso hpq h1
    have h3 := adm_tr_mem (hn (n + 1)) (hc n) (N := p) (by rw [← pow_mul, ← pow_succ]; exact hN _) hx
    rw [pow_succ p n, adm_sum_mul]
    refine (ih _ h3).trans ?_
    rw [pow_succ q n, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hq0 n)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm

import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Basic

open Filter

namespace ArtinSoluble.P.Phase.LevelWeights
noncomputable section
variable (p f e : ℕ)

def K (j : ℕ) : ℕ := min (j / (f - 1)) ((j + 1 + e) / f)
def D (j : ℕ) : ℝ := p ^ (f * K f e j) / p ^ (j + 1)
def wt (n : ℕ) : ℝ := ∑ j ∈ .range n, 1.1 * D p f e j

variable {p f e} {j k : ℕ}

@[simp] theorem K_zero : K f e 0 = 0 := by simp [K]
@[simp] theorem wt_zero : wt p f e 0 = 0 := rfl
theorem wt_succ : wt p f e (j + 1) = wt p f e j + 1.1 * D p f e j := Finset.sum_range_succ _ _
theorem K_mono (h : j ≤ k) : K f e j ≤ K f e k := by unfold K; gcongr
theorem D_nonneg : 0 ≤ D p f e j := by unfold D; positivity
theorem wt_mono : Monotone (wt p f e) :=
  monotone_nat_of_le_succ fun j => by rw [wt_succ]; linarith [D_nonneg (p := p) (f := f) (e := e) (j := j)]

theorem le_K (hf : 2 ≤ f) : k ≤ K f e j ↔ f * k ≤ j + k ∧ f * k ≤ j + 1 + e := by
  rw [K, le_min_iff, Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega), Nat.mul_sub_one, mul_comm]
  omega

variable (e j) in
theorem K_spec (hf : 2 ≤ f) : f * K f e j ≤ j + K f e j ∧ f * K f e j ≤ j + 1 + e ∧ j + 1 < f * K f e j + f := by
  have a := (le_K (e := e) (j := j) hf).1 le_rfl
  have b := (le_K (e := e) (j := j) (k := K f e j + 1) hf).not.1 (by omega)
  rw [mul_add] at b
  omega

variable [hp : Fact p.Prime]

theorem frac_le {a b c d : ℕ} (h : a + d ≤ c + b) : (p : ℝ) ^ a / p ^ b ≤ p ^ c / p ^ d := by
  rw [div_le_div_iff₀ (pow_pos pR0 _) (pow_pos pR0 _), ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ pR.le h

variable (hf : 2 ≤ f) (p e j)
include hf

theorem D_ge : 1 / (p : ℝ) ^ f ≤ D p f e j := frac_le (a := 0) (by have := K_spec e j hf; omega)
theorem D_le : D p f e j ≤ p ^ e := (frac_le (c := e) (d := 0) (by have := K_spec e j hf; omega)).trans (by simp)
theorem D_add : D p f e j ≤ D p f e (j + f) := by
  have := K_spec e j hf
  have : K f e j + 1 ≤ K f e (j + f) := (le_K hf).2 (by rw [mul_add]; omega)
  exact frac_le (by nlinarith)

theorem wt_f : 1 ≤ wt p f e f := by
  have : 1 ≤ K f e (f - 1) := (le_K hf).2 (by omega)
  have h : f - 1 + 1 = f := by omega
  have a : (p : ℝ) ^ 0 / p ^ 0 ≤ D p f e (f - 1) := frac_le (by nlinarith)
  have b := wt_succ (p := p) (f := f) (e := e) (j := f - 1)
  have c := wt_mono (p := p) (f := f) (e := e) (Nat.zero_le (f - 1))
  simp only [h, pow_zero, wt_zero] at a b c
  linarith

theorem wt_bounds : j * (1 / (p : ℝ) ^ f) ≤ wt p f e j ∧ wt p f e j ≤ 2 * j * p ^ e := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [wt_succ]; push_cast
    constructor <;> linarith [D_ge p e j hf, D_le p e j hf, D_nonneg (p := p) (f := f) (e := e) (j := j), ih.1, ih.2]

theorem wt_le (h7 : 7 ≤ p) : wt p f e (j + 1) + 1.1 * D p f e j ≤ 0.4 * p ^ K f e j := by
  have h7 : (7 : ℝ) ≤ p := mod_cast h7
  have a (j) : 7 * D p f e j ≤ p ^ K f e j := by
    have : D p f e j ≤ p ^ K f e j / p ^ 1 := frac_le (by have := K_spec e j hf; omega)
    rw [pow_one, le_div_iff₀ pR0] at this
    nlinarith [D_nonneg (p := p) (f := f) (e := e) (j := j)]
  induction j with
  | zero => have := a 0; simp only [wt_succ, wt_zero, K_zero, pow_zero] at *; linarith
  | succ j ih =>
    rw [wt_succ]
    have d0 := D_nonneg (p := p) (f := f) (e := e) (j := j + 1)
    rcases (K_mono (f := f) (e := e) (Nat.le_add_right j 1)).eq_or_lt with h | h
    · have : D p f e j = p * D p f e (j + 1) := by unfold D; rw [← h]; field_simp; ring
      rw [← h]; nlinarith
    · have : (p : ℝ) ^ (K f e j + 1) ≤ p ^ K f e (j + 1) := pow_le_pow_right₀ pR.le h
      rw [pow_succ] at this
      have b := (mul_le_mul_of_nonneg_left h7 (pow_pos (pR0 (p := p)) (K f e j)).le).trans this
      norm_num at ih ⊢
      linarith only [a (j + 1), b, ih, d0, D_nonneg (p := p) (f := f) (e := e) (j := j)]

theorem compare (e' : ℕ) : ∀ᶠ N in atTop, ∀ j, ∃ j', K f e' j' ≤ K f e j + N ∧
    wt p f e (j + 1) / p ^ e + 2 ≤ wt p f e' (j' + 1) / p ^ e' := by
  have p0 := pR0 (p := p)
  obtain ⟨t, M, h1, h2, h3⟩ : ∃ t M, M + e' = f * t + e ∧ e' ≤ t ∧ 2 * p ^ e' * p ^ f ≤ M := by
    generalize 2 * p ^ e' * p ^ f = c
    have : c + e' ≤ f * (c + e') := by nlinarith
    exact ⟨c + e', f * (c + e') + e - e', by omega⟩
  have (j : ℕ) : wt p f e j / p ^ e + 2 ≤ wt p f e' (M + j) / p ^ e' := by
    induction j with
    | zero =>
      rw [wt_zero, zero_div, zero_add, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (wt_bounds p e' M hf).1
      rw [mul_one_div, le_div_iff₀ (by positivity)]; exact_mod_cast h3
    | succ j ih =>
      have := K_spec e j hf
      have : K f e j + t ≤ K f e' (M + j) := (le_K hf).2 (by rw [mul_add]; omega)
      have : D p f e j / p ^ e ≤ D p f e' (M + j) / p ^ e' := by
        simp only [D, div_div, ← pow_add]; exact frac_le (by nlinarith)
      simp only [← add_assoc, wt_succ, add_div, mul_div_assoc]; linarith
  filter_upwards [eventually_ge_atTop (M + e' + 1)] with N hN j
  refine ⟨M + j, Nat.le_of_mul_le_mul_left (c := f) ?_ (by omega), this (j + 1)⟩
  nlinarith [(K_spec e j hf).2.2, (K_spec e' (M + j) hf).2.1]

end
end ArtinSoluble.P.Phase.LevelWeights

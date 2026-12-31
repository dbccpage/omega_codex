import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LeadingTerms.Pochhammer

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LeadingTermNonvanishing₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {ι : Type} [Fintype ι] (D J : Finset ι) (ε : ι → ℕ) (z : ι → ℂ) (s₀ : ℂ) (N : ℕ)

def off (x : ι) : ℕ := (if x ∈ J then 0 else 2 * N) + ε x % 2
def TT (x : ι) (n : ℕ) (s : ℂ) : ℂ := if Even (ε x + n) then Gammaℝ ((if x ∈ D then s + z x else 1) + n) else 0
def LeadingGammaTerm (x : ι) (n : ℕ) (s : ℂ) : ℂ :=
  if Even (ε x + n) then (if x ∈ D then scaledPochhammer (s + (z x + off J ε N x)) ((n - off J ε N x) / 2) else Gammaℝ (1 + n)) else 0
def PoleClearingFactor (x : ι) (s : ℂ) : ℂ := if x ∈ J then s - s₀ else 1
def AA (x : ι) (s : ℂ) : ℂ :=
  if x ∈ J then (2 * Real.pi)⁻¹ * (Gammaℝ (s - s₀ + 2))⁻¹ else if x ∈ D then (Gammaℝ (s + (z x + off J ε N x)))⁻¹ else 1

theorem differentiable_AA (x : ι) : Differentiable ℂ (AA D J ε z s₀ N x) := by
  unfold AA
  split_ifs
  · exact (differentiable_const _).mul (differentiable_Gammaℝ_inv.comp (by fun_prop : Differentiable ℂ fun s : ℂ => s - s₀ + 2))
  · exact differentiable_Gammaℝ_inv.comp (by fun_prop : Differentiable ℂ fun s : ℂ => s + (z x + off J ε N x))
  · exact differentiable_const _

theorem differentiable_QQ (x : ι) (n : ℕ) : Differentiable ℂ (LeadingGammaTerm D J ε z N x n) := by
  unfold LeadingGammaTerm
  split_ifs
  · exact scaledPochhammer_diff _ _
  · exact differentiable_const _
  · exact differentiable_const _

variable {D J ε z s₀ N}

theorem loc (hJD : J ⊆ D) (hJ : ∀ x ∈ J, ε x = 0 ∧ z x = -s₀) (x : ι) (n : ℕ) (s : ℂ) (hs : x ∈ D → 0 < (s + z x).re)
    (hn : x ∈ D → Even (ε x + n) → off J ε N x ≤ n) :
    PoleClearingFactor J s₀ x s * AA D J ε z s₀ N x s * TT D ε z x n s = LeadingGammaTerm D J ε z N x n s := by
  unfold TT LeadingGammaTerm
  by_cases he : Even (ε x + n)
  swap
  · rw [if_neg he, if_neg he, mul_zero]
  rw [if_pos he, if_pos he]
  by_cases hD : x ∈ D
  swap
  · have hxJ : x ∉ J := fun h => hD (hJD h)
    rw [if_neg hD, if_neg hD, PoleClearingFactor, AA, if_neg hxJ, if_neg hxJ, if_neg hD, one_mul, one_mul]
  rw [if_pos hD, if_pos hD]
  have ho := hn hD he
  set o := off J ε N x with hod
  have hpar : n = o + 2 * ((n - o) / 2) := by
    have h1 := Nat.even_iff.1 he
    rw [off] at hod
    split_ifs at hod <;> omega
  set j := (n - o) / 2
  have hw : 0 < (s + (z x + o)).re := by
    have := hs hD
    have ho0 : (0 : ℝ) ≤ o := Nat.cast_nonneg o
    simp only [add_re, natCast_re] at this ⊢
    linarith
  have e1 : s + z x + (n : ℂ) = s + (z x + o) + 2 * j := by
    conv_lhs => rw [hpar]
    push_cast; ring
  rw [e1, gam_scaledPochhammer hw]
  have hG := Gammaℝ_ne_zero_of_re_pos hw
  have key : PoleClearingFactor J s₀ x s * AA D J ε z s₀ N x s = (Gammaℝ (s + (z x + o)))⁻¹ := by
    by_cases hxJ : x ∈ J
    · have ho' : o = 0 := by rw [hod, off, if_pos hxJ, (hJ x hxJ).1]
      have hu : s + (z x + o) = s - s₀ := by rw [ho', (hJ x hxJ).2]; push_cast; ring
      rw [hu] at hw hG ⊢
      have hu0 : s - s₀ ≠ 0 := fun h => by rw [h] at hw; simp at hw
      rw [PoleClearingFactor, AA, if_pos hxJ, if_pos hxJ, Gammaℝ_add_two hu0]
      have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      field_simp
      push_cast
      field_simp
    · rw [PoleClearingFactor, AA, if_neg hxJ, if_neg hxJ, if_pos hD, one_mul]
  rw [key, inv_mul_cancel_left₀ hG]

theorem QQ_eq_zero_of_mem (hJD : J ⊆ D) (hJ : ∀ x ∈ J, ε x = 0 ∧ z x = -s₀) {x : ι} (hx : x ∈ J) {n : ℕ} (hn : n ≠ 0) : LeadingGammaTerm D J ε z N x n s₀ = 0 := by
  unfold LeadingGammaTerm
  split_ifs with he hD
  · have ho' : off J ε N x = 0 := by rw [off, if_pos hx, (hJ x hx).1]
    rw [ho', (hJ x hx).2]
    have : s₀ + (-s₀ + ((0 : ℕ) : ℂ)) = 0 := by push_cast; ring
    rw [this]
    refine scaledPochhammer_zero ?_
    rw [(hJ x hx).1] at he
    have := Nat.even_iff.1 he
    omega
  · exact (hD (hJD hx)).elim
  · rfl

theorem leadingGammaTerm_ne_zero (hJ : ∀ x ∈ J, ε x = 0 ∧ z x = -s₀) (hpos : ∀ x ∈ D \ J, 0 < (s₀ + z x).re + 2 * N) (x : ι) (n : ℕ) (he : Even (ε x + n))
    (hn : x ∈ J → n = 0) : LeadingGammaTerm D J ε z N x n s₀ ≠ 0 := by
  unfold LeadingGammaTerm
  rw [if_pos he]
  split_ifs with hD
  · by_cases hx : x ∈ J
    · rw [hn hx]; simp [scaledPochhammer]
    · refine scaledPochhammer_ne ?_ _
      have := hpos x (Finset.mem_sdiff.2 ⟨hD, hx⟩)
      have h2 : (0 : ℝ) ≤ (ε x % 2 : ℕ) := Nat.cast_nonneg _
      rw [off, if_neg hx]
      simp only [add_re, natCast_re] at this ⊢
      push_cast at h2 ⊢
      linarith
  · refine Gammaℝ_ne_zero_of_re_pos ?_
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    simp only [add_re, one_re, natCast_re]
    linarith
end

end GeneralLinearForms.GodementJacquet.LeadingTermNonvanishing₂

import Mathlib
noncomputable section
namespace PadicSections.G.PadicComplexNormValues

theorem algCl_norm_rat {l : ℕ} [Fact l.Prime] (y : PadicAlgCl l) (hy : y ≠ 0) :
    ∃ q : ℚ, ‖y‖ = (l : ℝ) ^ (q : ℝ) := by
  have hint : IsIntegral ℚ_[l] y := Algebra.IsIntegral.isIntegral y
  have h0 : (minpoly ℚ_[l] y).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hy
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    Padic.norm_eq_zpow_neg_valuation h0]
  refine ⟨(-((minpoly ℚ_[l] y).coeff 0).valuation : ℤ) / ((minpoly ℚ_[l] y).natDegree : ℚ), ?_⟩
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  rw [← Real.rpow_intCast, ← Real.rpow_mul hl.le]
  congr 1
  push_cast
  ring

theorem cl_norm_rat {l : ℕ} [Fact l.Prime] (x : ℂ_[l]) (hx : x ≠ 0) :
    ∃ q : ℚ, ‖x‖ = (l : ℝ) ^ (q : ℝ) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨y, hy⟩ : ∃ y : PadicAlgCl l, dist x (y : ℂ_[l]) < ‖x‖ := by
    have hd := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl l))
    obtain ⟨y, hb⟩ := hd.exists_mem_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self hpos⟩
    exact ⟨y, by rw [Metric.mem_ball, dist_comm] at hb; exact hb⟩
  rw [dist_eq_norm] at hy
  have heq : ‖(y : ℂ_[l])‖ = ‖x‖ := by
    have h1 : ‖(y : ℂ_[l])‖ ≤ max ‖x‖ ‖(y : ℂ_[l]) - x‖ := by
      simpa using IsUltrametricDist.norm_add_le_max x ((y : ℂ_[l]) - x)
    have h2 : ‖x‖ ≤ max ‖(y : ℂ_[l])‖ ‖x - y‖ := by
      simpa using IsUltrametricDist.norm_add_le_max (y : ℂ_[l]) (x - y)
    rw [norm_sub_rev] at h1
    rcases le_total ‖(y : ℂ_[l])‖ ‖x‖ with h | h
    · rcases lt_or_eq_of_le h with h' | h'
      · exact absurd h2 (by rw [not_le]; exact max_lt h' hy)
      · exact h'
    · exact le_antisymm (h1.trans (by simp [hy.le])) h
  have hy0 : y ≠ 0 := by
    rintro rfl; simp at heq; exact hpos.ne' heq.symm
  obtain ⟨q, hq⟩ := algCl_norm_rat y hy0
  exact ⟨q, by rw [← heq, PadicComplex.norm_extends, hq]⟩

theorem rpow_irr {l : ℕ} [Fact l.Prime] (α a c : ℚ) (k : ℤ) (hk : k ≠ 0) :
    (l : ℝ) ^ (a : ℝ) * ((l : ℝ) ^ ((α : ℝ) - √2)) ^ (k : ℝ) ≠ (l : ℝ) ^ (c : ℝ) := by
  intro h
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hl : (0 : ℝ) < l := by linarith
  rw [← Real.rpow_mul hl.le, ← Real.rpow_add hl] at h
  have he : (a : ℝ) + ((α : ℝ) - √2) * k = c := le_antisymm
    ((Real.rpow_le_rpow_left_iff hl1).mp h.le) ((Real.rpow_le_rpow_left_iff hl1).mp h.ge)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have : √2 = ((a + α * k - c) / k : ℚ) := by
    push_cast; field_simp; linarith
  exact irrational_sqrt_two ⟨_, this.symm⟩

end PadicSections.G.PadicComplexNormValues

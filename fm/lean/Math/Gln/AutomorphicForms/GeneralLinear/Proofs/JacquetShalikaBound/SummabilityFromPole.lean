import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaLocalBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.JacquetShalikaBound

theorem pure_real (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (Q : ℝ) (hQ : 0 < Q) (P₂ K₂ A₁ A₂ : ℝ) (hP : 0 < P₂)
    (h : ∀ (N : ℕ) (σ : ℝ), 1 < σ → σ ≤ 2 → 0 < P₂ / (σ - 1) - K₂ →
      (∑ j ∈ Finset.range N, c j / Q ^ (σ * j)) * (P₂ / (σ - 1) - K₂) ≤ A₁ / (σ - 1) + A₂) :
    Summable fun j : ℕ => c j / Q ^ j := by
  refine summable_of_sum_range_le (c := A₁ / P₂) (fun j => div_nonneg (hc j) (pow_nonneg hQ.le _)) fun N => ?_
  have hcont : Continuous fun σ : ℝ => (∑ j ∈ Finset.range N, c j / Q ^ (σ * j)) * (P₂ - K₂ * (σ - 1)) := by
    refine Continuous.mul (continuous_finsetSum _ fun j _ => ?_) (by fun_prop)
    refine Continuous.div continuous_const ?_ fun σ => (Real.rpow_pos_of_pos hQ _).ne'
    exact Continuous.rpow continuous_const (by fun_prop) fun σ => Or.inl hQ.ne'
  have hcont2 : Continuous fun σ : ℝ => A₁ + A₂ * (σ - 1) := by fun_prop
  have t1 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have t2 := (hcont2.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hpos : Continuous fun σ : ℝ => P₂ - K₂ * (σ - 1) := by fun_prop
  have ev0 : ∀ᶠ σ in 𝓝 (1 : ℝ), 0 < P₂ - K₂ * (σ - 1) :=
    (hpos.tendsto 1).eventually (lt_mem_nhds (by simpa using hP))
  have ev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), (∑ j ∈ Finset.range N, c j / Q ^ (σ * j)) * (P₂ - K₂ * (σ - 1)) ≤ A₁ + A₂ * (σ - 1) := by
    have e2 : ∀ᶠ σ in 𝓝[>] (1 : ℝ), σ ∈ Set.Ioc (1 : ℝ) 2 := Ioc_mem_nhdsGT (by norm_num)
    filter_upwards [e2, ev0.filter_mono nhdsWithin_le_nhds] with σ hσ h0
    have hx : 0 < σ - 1 := sub_pos.2 hσ.1
    have e3 : P₂ / (σ - 1) - K₂ = (P₂ - K₂ * (σ - 1)) / (σ - 1) := by field_simp
    have := h N σ hσ.1 hσ.2 (by rw [e3]; exact div_pos h0 hx)
    rw [e3] at this
    have e4 : A₁ / (σ - 1) + A₂ = (A₁ + A₂ * (σ - 1)) / (σ - 1) := by field_simp
    rw [e4, ← mul_div_assoc, div_le_div_iff_of_pos_right hx] at this
    exact this
  have := le_of_tendsto_of_tendsto t1 t2 ev
  simp only [sub_self, mul_zero, sub_zero, add_zero, one_mul, Real.rpow_natCast] at this
  rwa [le_div_iff₀ hP]

theorem summable_div_pow_of_ennreal_pole_bound (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (Q : ℝ) (hQ : 0 < Q) (P₂ K₂ C P K B : ℝ) (hP : 0 < P₂)
    (h : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (∑' j : ℕ, ENNReal.ofReal (c j / Q ^ (σ * j))) * ENNReal.ofReal (P₂ / (σ - 1) - K₂) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (P / (σ - 1) + K) + ENNReal.ofReal B)) :
    Summable fun j : ℕ => c j / Q ^ j := by
  refine pure_real c hc Q hQ P₂ K₂ (|C| * |P|) (|C| * (|K| + |B|)) hP fun N σ h1 h2 h0 => ?_
  have hx : 0 < σ - 1 := sub_pos.2 h1
  have hnn : ∀ j ∈ Finset.range N, 0 ≤ c j / Q ^ (σ * j) := fun j _ => div_nonneg (hc j) (Real.rpow_pos_of_pos hQ _).le
  have a1 : ENNReal.ofReal (∑ j ∈ Finset.range N, c j / Q ^ (σ * j)) ≤ ∑' j : ℕ, ENNReal.ofReal (c j / Q ^ (σ * j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]; exact ENNReal.sum_le_tsum _
  have a2 : ENNReal.ofReal C * (ENNReal.ofReal (P / (σ - 1) + K) + ENNReal.ofReal B) ≤
      ENNReal.ofReal (|C| * |P| / (σ - 1) + |C| * (|K| + |B|)) := by
    have e : |C| * |P| / (σ - 1) + |C| * (|K| + |B|) = |C| * ((|P| / (σ - 1) + |K|) + |B|) := by ring
    have p0 : 0 ≤ |P| / (σ - 1) + |K| := add_nonneg (div_nonneg (abs_nonneg _) hx.le) (abs_nonneg _)
    rw [e, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_add p0 (abs_nonneg _)]
    gcongr
    · exact le_abs_self _
    · exact le_abs_self _
    · exact le_abs_self _
    · exact le_abs_self _
  have a3 := (mul_le_mul_left a1 (ENNReal.ofReal (P₂ / (σ - 1) - K₂))).trans ((h σ h1 h2).trans a2)
  rw [← ENNReal.ofReal_mul (Finset.sum_nonneg hnn)] at a3
  refine (ENNReal.ofReal_le_ofReal_iff ?_).1 a3
  positivity

end GeneralLinearForms.Proofs₂.JacquetShalikaLocalBound

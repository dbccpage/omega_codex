import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.ChainRule
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Finsupp Filter Topology

noncomputable section

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] {g1 g2 : ℕ}

theorem restr_prod {ι : Type*} (r : Fin g2 → ℝ) (hr : ∀ i, 0 < r i)
    (F : ι → MvPowerSeries (Fin g2) Cp) (s : Finset ι) (hF : ∀ i ∈ s, IsRestricted r (F i)) :
    IsRestricted r (∏ i ∈ s, F i) ∧ polyradiusGaussNorm r (∏ i ∈ s, F i) ≤ ∏ i ∈ s, polyradiusGaussNorm r (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨isRestricted_one r, ?_⟩
    simp only [Finset.prod_empty]
    refine polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => ?_
    rw [coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | insert a s has ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have ha := hF a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert has, Finset.prod_insert has]
    refine ⟨isRestricted.mul r ha h1, ?_⟩
    rw [polyradiusGaussNorm_mul hr ha h1]
    exact mul_le_mul_of_nonneg_left h2 (polyradiusGaussNorm_nonneg _ _)

theorem isRestricted_pow_and_gaussNorm_pow_le₂ (r : Fin g2 → ℝ) (hr : ∀ i, 0 < r i) {x : MvPowerSeries (Fin g2) Cp}
    (hx : IsRestricted r x) (n : ℕ) :
    IsRestricted r (x ^ n) ∧ polyradiusGaussNorm r (x ^ n) ≤ polyradiusGaussNorm r x ^ n := by
  have := restr_prod r hr (fun _ : Fin n => x) Finset.univ (fun _ _ => hx)
  simpa using this

theorem isRestricted_prod_pow_and_gaussNorm_le (ρ : Fin g1 → ℝ) (r : Fin g2 → ℝ) (hr : ∀ i, 0 < r i)
    {a : Fin g1 → MvPowerSeries (Fin g2) Cp} (haR : ∀ j, IsRestricted r (a j))
    (hab : ∀ j, polyradiusGaussNorm r (a j) ≤ ρ j) (d : Fin g1 →₀ ℕ) :
    IsRestricted r (d.prod fun s e => a s ^ e) ∧
      polyradiusGaussNorm r (d.prod fun s e => a s ^ e) ≤ d.prod (ρ · ^ ·) := by
  obtain ⟨h1, h2⟩ := restr_prod r hr (fun s => a s ^ d s) d.support
    (fun s _ => (isRestricted_pow_and_gaussNorm_pow_le₂ r hr (haR s) (d s)).1)
  refine ⟨h1, h2.trans ?_⟩
  refine Finset.prod_le_prod₀ (fun s _ => polyradiusGaussNorm_nonneg _ _) fun s _ => ?_
  exact (isRestricted_pow_and_gaussNorm_pow_le₂ r hr (haR s) (d s)).2.trans
    (pow_le_pow_left₀ (polyradiusGaussNorm_nonneg _ _) (hab s) _)

theorem radPow_nonneg {g : ℕ} {ρ : Fin g → ℝ} (hρ : ∀ j, 0 < ρ j) (d : Fin g →₀ ℕ) :
    0 ≤ d.prod (ρ · ^ ·) := (polyradius_prod_pow_pos₂ hρ d).le

theorem subst_gauss (ρ : Fin g1 → ℝ) (hρ : ∀ j, 0 < ρ j) (r : Fin g2 → ℝ)
    (hr : ∀ i, 0 < r i) {a : Fin g1 → MvPowerSeries (Fin g2) Cp}
    (ha0 : ∀ j, constantCoeff (a j) = 0) (haR : ∀ j, IsRestricted r (a j))
    (hab : ∀ j, polyradiusGaussNorm r (a j) ≤ ρ j) {f : MvPowerSeries (Fin g1) Cp}
    (hf : IsRestricted ρ f) :
    IsRestricted r (subst a f) ∧ polyradiusGaussNorm r (subst a f) ≤ polyradiusGaussNorm ρ f := by
  classical
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hterm : ∀ (e : Fin g2 →₀ ℕ) (d : Fin g1 →₀ ℕ),
      ‖coeff d f • coeff e (d.prod fun s e => a s ^ e)‖ * e.prod (r · ^ ·) ≤
        ‖coeff d f‖ * d.prod (ρ · ^ ·) := by
    intro e d
    rw [smul_eq_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain ⟨h1, h2⟩ := isRestricted_prod_pow_and_gaussNorm_le ρ r hr haR hab d
    exact (norm_coeff_mul_le_polyradiusGaussNorm h1 e).trans h2
  have hcoeff : ∀ e : Fin g2 →₀ ℕ, ∀ M : ℝ, 0 ≤ M →
      (∀ d : Fin g1 →₀ ℕ, ‖coeff d f • coeff e (d.prod fun s e => a s ^ e)‖ * e.prod (r · ^ ·) ≤ M) →
      ‖coeff e (subst a f)‖ * e.prod (r · ^ ·) ≤ M := by
    intro e M hM h
    have hpos : 0 < e.prod (r · ^ ·) := polyradius_prod_pow_pos₂ hr e
    rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f e), ← le_div_iff₀ hpos]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hM hpos.le)
      fun d _ => ?_
    rw [le_div_iff₀ hpos]
    exact h d
  constructor
  ·
    show Tendsto (fun e => ‖coeff e (subst a f)‖ * e.prod (r · ^ ·)) cofinite (𝓝 0)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have hD : {d : Fin g1 →₀ ℕ | ¬ ‖coeff d f‖ * d.prod (ρ · ^ ·) < ε / 2}.Finite := by
      have := hf.eventually (gt_mem_nhds hε2)
      exact Filter.eventually_cofinite.mp this
    have hE : ∀ d ∈ {d : Fin g1 →₀ ℕ | ¬ ‖coeff d f‖ * d.prod (ρ · ^ ·) < ε / 2},
        ∀ᶠ e in cofinite, ‖coeff e (d.prod fun s e => a s ^ e)‖ * e.prod (r · ^ ·) <
          ε / 2 / (‖coeff d f‖ + 1) := by
      intro d _
      have hpos : 0 < ε / 2 / (‖coeff d f‖ + 1) := by positivity
      exact (isRestricted_prod_pow_and_gaussNorm_le ρ r hr haR hab d).1.eventually (gt_mem_nhds hpos)
    have hall := (Filter.eventually_all_finite hD).mpr hE
    filter_upwards [hall] with e he
    have hnn : 0 ≤ ‖coeff e (subst a f)‖ * e.prod (r · ^ ·) :=
      mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ hr e).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    refine lt_of_le_of_lt (hcoeff e (ε / 2) hε2.le fun d => ?_) (by linarith)
    by_cases hd : ‖coeff d f‖ * d.prod (ρ · ^ ·) < ε / 2
    · exact (hterm e d).trans hd.le
    · have h1 := he d hd
      rw [smul_eq_mul, norm_mul, mul_assoc]
      have h2 : ‖coeff e (d.prod fun s e => a s ^ e)‖ * e.prod (r · ^ ·) ≤
          ε / 2 / (‖coeff d f‖ + 1) := h1.le
      calc ‖coeff d f‖ * (‖coeff e (d.prod fun s e => a s ^ e)‖ * e.prod (r · ^ ·))
          ≤ ‖coeff d f‖ * (ε / 2 / (‖coeff d f‖ + 1)) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ ≤ (‖coeff d f‖ + 1) * (ε / 2 / (‖coeff d f‖ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp
  · refine polyradiusGaussNorm_le_of_forall_le (polyradiusGaussNorm_nonneg _ _) fun e => ?_
    exact hcoeff e _ (polyradiusGaussNorm_nonneg _ _) fun d => (hterm e d).trans (norm_coeff_mul_le_polyradiusGaussNorm hf d)

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf

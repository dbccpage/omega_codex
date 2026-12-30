import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.PolyradiusGaussNorm

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries Filter Topology

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {σ τ : Type}

theorem isRestricted_subst_and_gaussNorm_subst_le [Fintype σ] {ρ : σ → ℝ} {ρ' : τ → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ j, 0 < ρ' j)
    {a : σ → MvPowerSeries τ K} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (haR : ∀ i, IsRestricted ρ' (a i)) (hab : ∀ i, gaussNorm (fun x : K => ‖x‖) ρ' (a i) ≤ ρ i)
    {f : MvPowerSeries σ K} (hf : IsRestricted ρ f) :
    IsRestricted ρ' (subst a f) ∧
      gaussNorm (fun x : K => ‖x‖) ρ' (subst a f) ≤ gaussNorm (fun x : K => ‖x‖) ρ f := by
  classical
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hterm : ∀ (e : τ →₀ ℕ) (d : σ →₀ ℕ),
      ‖coeff d f • coeff e (d.prod fun s e => a s ^ e)‖ * e.prod (ρ' · ^ ·) ≤
        ‖coeff d f‖ * d.prod (ρ · ^ ·) := by
    intro e d
    rw [smul_eq_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain ⟨h1, h2⟩ := isRestricted_finsupp_prod_pow_and_gaussNorm_le ρ hρ' haR hab d
    exact (norm_coeff_mul_prod_pow_le_gaussNorm h1 e).trans h2
  have hcoeff : ∀ e : τ →₀ ℕ, ∀ M : ℝ, 0 ≤ M →
      (∀ d : σ →₀ ℕ, ‖coeff d f • coeff e (d.prod fun s e => a s ^ e)‖ * e.prod (ρ' · ^ ·) ≤ M) →
      ‖coeff e (subst a f)‖ * e.prod (ρ' · ^ ·) ≤ M := by
    intro e M hM h
    have hpos : 0 < e.prod (ρ' · ^ ·) := polyradius_prod_pow_pos hρ' e
    rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f e), ← le_div_iff₀ hpos]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hM hpos.le)
      fun d _ => ?_
    rw [le_div_iff₀ hpos]
    exact h d
  constructor
  · show Tendsto (fun e => ‖coeff e (subst a f)‖ * e.prod (ρ' · ^ ·)) cofinite (𝓝 0)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have hD : {d : σ →₀ ℕ | ¬ ‖coeff d f‖ * d.prod (ρ · ^ ·) < ε / 2}.Finite := by
      have := hf.eventually (gt_mem_nhds hε2)
      exact Filter.eventually_cofinite.mp this
    have hE : ∀ d ∈ {d : σ →₀ ℕ | ¬ ‖coeff d f‖ * d.prod (ρ · ^ ·) < ε / 2},
        ∀ᶠ e in cofinite, ‖coeff e (d.prod fun s e => a s ^ e)‖ * e.prod (ρ' · ^ ·) <
          ε / 2 / (‖coeff d f‖ + 1) := by
      intro d _
      have hpos : 0 < ε / 2 / (‖coeff d f‖ + 1) := by positivity
      exact (isRestricted_finsupp_prod_pow_and_gaussNorm_le ρ hρ' haR hab d).1.eventually (gt_mem_nhds hpos)
    have hall := (Filter.eventually_all_finite hD).mpr hE
    filter_upwards [hall] with e he
    have hnn : 0 ≤ ‖coeff e (subst a f)‖ * e.prod (ρ' · ^ ·) :=
      mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos hρ' e).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    refine lt_of_le_of_lt (hcoeff e (ε / 2) hε2.le fun d => ?_) (by linarith)
    by_cases hd : ‖coeff d f‖ * d.prod (ρ · ^ ·) < ε / 2
    · exact (hterm e d).trans hd.le
    · have h1 := he d hd
      rw [smul_eq_mul, norm_mul, mul_assoc]
      have h2 : ‖coeff e (d.prod fun s e => a s ^ e)‖ * e.prod (ρ' · ^ ·) ≤
          ε / 2 / (‖coeff d f‖ + 1) := h1.le
      calc ‖coeff d f‖ * (‖coeff e (d.prod fun s e => a s ^ e)‖ * e.prod (ρ' · ^ ·))
          ≤ ‖coeff d f‖ * (ε / 2 / (‖coeff d f‖ + 1)) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ ≤ (‖coeff d f‖ + 1) * (ε / 2 / (‖coeff d f‖ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp
  · refine gaussNorm_le_of_norm_coeff_mul_prod_pow_le (polyradius_gaussNorm_nonneg _ _) fun e => ?_
    exact hcoeff e _ (polyradius_gaussNorm_nonneg _ _) fun d => (hterm e d).trans (norm_coeff_mul_prod_pow_le_gaussNorm hf d)

end

end AbsoluteGrothendieck.UltrametricPolydiscs

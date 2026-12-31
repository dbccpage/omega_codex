import Gln.Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
section
open Filter MeasureTheory Equiv Topology Finset
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace CharacterCubeMean
variable {n : ℕ}

theorem geo_le (z : ℂ) (hz : ‖z‖ = 1) (N : ℕ) : ‖∑ a ∈ range N, z ^ a‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hz]

theorem geo_le2 (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) (N : ℕ) :
    ‖∑ a ∈ range N, z ^ a‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq h1, norm_div]
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  apply div_le_div_of_nonneg_right _ hp.le
  calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

def g (u : ℂˣ) (m : ℤ) (r : ℕ) : ℂ := ((r + 1 : ℂ))⁻¹ * ∑ a : Fin (r + 1), ((u ^ (m + (a : ℤ)) : ℂˣ) : ℂ)

theorem norm_r (r : ℕ) : ‖((r : ℂ) + 1)‖ = (r : ℝ) + 1 := by
  rw [show ((r : ℂ) + 1) = ((r + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]; push_cast; rfl

theorem g_eq (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1) (m : ℤ) (r : ℕ) :
    ‖g u m r‖ = ((r : ℝ) + 1)⁻¹ * ‖∑ a ∈ range (r + 1), (u : ℂ) ^ a‖ := by
  have : ∑ a : Fin (r + 1), ((u ^ (m + (a : ℤ)) : ℂˣ) : ℂ) =
      (u : ℂ) ^ m * ∑ a ∈ range (r + 1), (u : ℂ) ^ a := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun a => (u : ℂ) ^ m * (u : ℂ) ^ a)]
    refine sum_congr rfl fun a _ => ?_
    rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
  rw [g, this, norm_mul, norm_mul, norm_inv, norm_r, norm_zpow, hu, one_zpow, one_mul]

theorem g_le1 (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1) (m : ℤ) (r : ℕ) : ‖g u m r‖ ≤ 1 := by
  rw [g_eq u hu, inv_mul_le_iff₀ (by positivity), mul_one]
  have := geo_le _ hu (r + 1)
  push_cast at this
  exact this

theorem g_le2 (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1) (h1 : (u : ℂ) ≠ 1) (m : ℤ) (r : ℕ) :
    ‖g u m r‖ ≤ 2 / ‖(u : ℂ) - 1‖ * (1 / ((r : ℝ) + 1)) := by
  rw [g_eq u hu, one_div, mul_comm _ ((r : ℝ) + 1)⁻¹]
  exact mul_le_mul_of_nonneg_left (geo_le2 _ hu h1 _) (inv_nonneg.2 (by positivity))

theorem chi (x : Fin n → ℂˣ) (s s' : Perm (Fin n)) (w : W n) :
    (∏ i, x i ^ (pw s w - pw s' w) i : ℂˣ) = ∏ j, (x (s j) / x (s' j)) ^ w j := by
  simp only [Pi.sub_apply, permWeight_apply₂, zpow_sub, prod_div_distrib, div_zpow]
  have e : ∀ σ : Perm (Fin n), ∏ i, x i ^ w (σ⁻¹ i) = ∏ j, x (σ j) ^ w j := fun σ => by
    rw [← Equiv.prod_comp σ fun i => x i ^ w (σ⁻¹ i)]
    simp [Perm.inv_def]
  rw [prod_mul_distrib, prod_inv_distrib, e s, e s', div_eq_mul_inv]

theorem mean (x : Fin n → ℂˣ) (s s' : Perm (Fin n)) (M : W n) (r : ℕ) :
    ((r + 1 : ℂ) ^ n)⁻¹ * ∑ c : Fin n → Fin (r + 1),
      ((∏ i, x i ^ (pw s (M + fun i => (c i : ℤ)) - pw s' (M + fun i => (c i : ℤ))) i : ℂˣ) : ℂ) =
    ∏ j, g (x (s j) / x (s' j)) (M j) r := by
  simp only [chi, g, Units.coe_prod, Pi.add_apply]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow, Fintype.prod_sum]

theorem evalTorus_variable_eq_torusCoord (t : T n) (i : Fin n) : ev t (laurentMonomial₃ (er i)) = (tc t i : ℂ) := by
  rw [evalTorus_monomial, er, UnitAddTorus.mFourier_single, fourier_one]
  simp [tc]

theorem tc_injective_of_eval_Del_ne_zero (t : T n) (h : ev t (Del n) ≠ 0) : Function.Injective (tc t) := by
  intro i j hij
  by_contra hne
  apply h
  rw [Del, map_prod]
  refine prod_eq_zero (i := (i, j)) (by simp [hne]) ?_
  rw [map_sub, evalTorus_variable_eq_torusCoord, evalTorus_variable_eq_torusCoord, hij, sub_self]

theorem norm_torusCoord_div (t : T n) (a b : Fin n) : ‖((tc t a / tc t b : ℂˣ) : ℂ)‖ = 1 := by
  rw [Units.val_div_eq_div_val, norm_div, norm_torusCoord, norm_torusCoord, div_one]

theorem E_eq (t : T n) (s s' : Perm (Fin n)) (M : W n) (r : ℕ) :
    ((r + 1 : ℂ) ^ n)⁻¹ * ∑ c : Fin n → Fin (r + 1),
      ev t (laurentMonomial₃ (pw s (M + fun i => (c i : ℤ)) - pw s' (M + fun i => (c i : ℤ)))) =
    ∏ j, g (tc t (s j) / tc t (s' j)) (M j) r := by
  simp only [evalTorus_eq_evalUnits, evalUnits_monomial]
  exact mean _ s s' M r

theorem E_le1 (t : T n) (s s' : Perm (Fin n)) (M : W n) (r : ℕ) :
    ‖∏ j, g (tc t (s j) / tc t (s' j)) (M j) r‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => g_le1 _ (norm_torusCoord_div t _ _) _ _

theorem E_lim (t : T n) (h : Function.Injective (tc t)) (s s' : Perm (Fin n)) (hss : s ≠ s')
    (M : ℕ → W n) : Tendsto (fun r => ∏ j, g (tc t (s j) / tc t (s' j)) (M r j) r) atTop (𝓝 0) := by
  obtain ⟨j0, hj⟩ : ∃ j, s j ≠ s' j := by
    by_contra hc
    push Not at hc
    exact hss (Equiv.ext hc)
  have h1 : ((tc t (s j0) / tc t (s' j0) : ℂˣ) : ℂ) ≠ 1 := fun e =>
    hj (h (div_eq_one.1 (Units.val_eq_one.1 e)))
  set K := 2 / ‖((tc t (s j0) / tc t (s' j0) : ℂˣ) : ℂ) - 1‖
  refine squeeze_zero_norm (a := fun r : ℕ => K * (1 / ((r : ℝ) + 1))) (fun r => ?_) ?_
  · rw [norm_prod, ← mul_prod_erase _ _ (mem_univ j0)]
    calc _ ≤ ‖g (tc t (s j0) / tc t (s' j0)) (M r j0) r‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => g_le1 _ (norm_torusCoord_div t _ _) _ _
      _ ≤ _ := by rw [mul_one]; exact g_le2 _ (norm_torusCoord_div t _ _) h1 _ _
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K

end CharacterCubeMean
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology Finset
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace CharacterCubeMean

theorem integrable_cont {n : ℕ} (μ : Measure (T n)) [IsFiniteMeasure μ] {f : T n → ℂ}
    (hf : Continuous f) : Integrable f μ :=
  memLp_one_iff_integrable.1 (MemLp.of_bound hf.aestronglyMeasurable ‖(⟨f, hf⟩ : C(T n, ℂ))‖
    (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm (⟨f, hf⟩ : C(T n, ℂ)) x))

end CharacterCubeMean

theorem avg : Avg := by
  intro n μ _ φ s s' M hφ hss
  set A : T n → ℂ := fun t => φ t * ev t (Del n) with hAdef
  set E : ℕ → T n → ℂ := fun r t => ((r + 1 : ℂ) ^ n)⁻¹ * ∑ c : Fin n → Fin (r + 1),
    ev t (laurentMonomial₃ (pw s (M r + fun i => (c i : ℤ)) - pw s' (M r + fun i => (c i : ℤ)))) with hEdef
  have hA : Continuous A := hφ.mul (continuous_ev _)
  have hE : ∀ r, Continuous (E r) := fun r =>
    continuous_const.mul (continuous_finsetSum _ fun c _ => continuous_ev _)
  have key : ∀ r : ℕ, ((r + 1 : ℂ) ^ n)⁻¹ * ∑ c : Fin n → Fin (r + 1),
      ∫ t, φ t * ev t (Del n) * ev t (laurentMonomial₃ (pw s (M r + fun i => (c i : ℤ)) -
        pw s' (M r + fun i => (c i : ℤ)))) ∂μ = ∫ t, A t * E r t ∂μ := by
    intro r
    have hi : ∀ c : Fin n → Fin (r + 1), Integrable (fun t => φ t * ev t (Del n) *
        ev t (laurentMonomial₃ (pw s (M r + fun i => (c i : ℤ)) - pw s' (M r + fun i => (c i : ℤ))))) μ :=
      fun c => CharacterCubeMean.integrable_cont μ ((hφ.mul (continuous_ev _)).mul (continuous_ev _))
    rw [← integral_finsetSum _ fun c _ => hi c, ← integral_const_mul]
    congr 1
    funext t
    simp only [hAdef, hEdef, Finset.mul_sum]
    exact sum_congr rfl fun c _ => by ring
  refine Tendsto.congr (fun r => (key r).symm) ?_
  have hEe : ∀ r t, E r t = ∏ j, CharacterCubeMean.g (tc t (s j) / tc t (s' j)) (M r j) r :=
    fun r t => CharacterCubeMean.E_eq t s s' (M r) r
  have h0 := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun r t => A t * E r t)
    (f := fun _ => 0) (fun t => ‖A t‖) (fun r => (hA.mul (hE r)).aestronglyMeasurable)
    (CharacterCubeMean.integrable_cont μ hA).norm
    (fun r => ae_of_all _ fun t => by
      rw [norm_mul, hEe]
      exact mul_le_of_le_one_right (norm_nonneg _) (CharacterCubeMean.E_le1 t s s' (M r) r))
    (ae_of_all _ fun t => by
      by_cases hD : ev t (Del n) = 0
      · simp [hAdef, hD]
      · simp only [hEe]
        simpa using (CharacterCubeMean.E_lim t (CharacterCubeMean.tc_injective_of_eval_Del_ne_zero t hD) s s' hss M).const_mul (A t))
  simpa using h0

end SchurFunctorLifts

end
end

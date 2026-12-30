import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.LaurentEntire
open MeasureTheory Filter Topology Complex
open scoped FourierTransform
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
theorem tprod_continuous_ne_zero_norm_le {ι : Type} {u : ι → ℝ} (hu : Summable u) {l : ι → ℝ → ℂ} (hc : ∀ i, Continuous (l i))
    (h : ∀ i τ, ‖l i τ - 1‖ ≤ u i) (h0 : ∀ i τ, l i τ ≠ 0) : Continuous (fun τ => ∏' i, l i τ) ∧
    (∀ τ, ∏' i, l i τ ≠ 0) ∧ ∀ τ, ‖∏' i, l i τ‖ ≤ Real.exp (∑' i, u i) := by
  have e : ∀ i τ, l i τ = 1 + (l i τ - 1) := fun _ _ => by ring
  have s : ∀ τ, Summable fun i => ‖l i τ - 1‖ := fun τ =>
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => h i τ
  refine ⟨?_, fun τ => ?_, fun τ => ?_⟩
  · have := hu.hasProdLocallyUniformlyOn_one_add (f := fun i τ => l i τ - 1) isOpen_univ
      (Eventually.of_forall fun i τ _ => h i τ) fun i => ((hc i).sub continuous_const).continuousOn
    simp only [← e] at this
    rw [← continuousOn_univ]
    exact TendstoLocallyUniformlyOn.continuousOn this (Frequently.of_forall fun t =>
      (continuous_finsetProd t fun i _ => hc i).continuousOn)
  · have := tprod_one_add_ne_zero_of_summable (f := fun i => l i τ - 1) (fun i => by
      rw [← e]; exact h0 i τ) (s τ)
    simpa only [← e] using this
  · have m := (multipliable_one_add_of_summable (s τ)).hasProd
    have := le_of_tendsto' (Tendsto.norm m) (b := Real.exp (∑' i, u i)) fun t => by
      have a := t.norm_prod_one_add_sub_one_le fun i => l i τ - 1
      have b := norm_le_norm_sub_add (∏ i ∈ t, (1 + (l i τ - 1))) 1
      have c : ∑ i ∈ t, ‖l i τ - 1‖ ≤ ∑' i, u i := (Finset.sum_le_sum fun i _ => h i τ).trans
        (hu.sum_le_tsum t fun i _ => (norm_nonneg _).trans (h i τ))
      have := Real.exp_le_exp.2 c
      rw [norm_one] at b
      linarith
    simpa only [← e] using this
theorem line_ne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f ≠ 0) (ς : ℝ) :
    ∀ᶠ τ : ℝ in 𝓝[≠] 0, f (ς + τ * I) ≠ 0 := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  rcases (hf.analyticAt ς).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (funext fun z => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ _) h (Set.mem_univ z)) h0
  · refine Tendsto.eventually (f := fun τ : ℝ => (ς + τ * I : ℂ)) (p := fun z => f z ≠ 0) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) h
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      simpa using hτ
theorem mellin_ne {g : ℝ → ℂ} (hc : Continuous g) (hi : Integrable g) (h0 : g ≠ 0) (ς : ℝ) :
    ∃ u : ℝ, 0 < u ∧ ∫ τ : ℝ, g τ * (u : ℂ) ^ (ς + τ * I : ℂ) ≠ 0 := by
  by_contra hh
  push Not at hh
  have z : 𝓕 g = 0 := by
    funext w
    have := hh (Real.exp (-2 * Real.pi * w)) (Real.exp_pos _)
    have e : ∀ τ : ℝ, g τ * (Real.exp (-2 * Real.pi * w) : ℂ) ^ (ς + τ * I : ℂ) =
        cexp (↑(-2 * Real.pi * w) * ς) * (cexp (↑(-2 * Real.pi * τ * w) * I) • g τ) := fun τ => by
      rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← ofReal_log (Real.exp_pos _).le,
        Real.log_exp, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, mul_comm]
      congr 2; push_cast; ring
    simp only [e, integral_const_mul] at this
    rw [Real.fourier_real_eq_integral_exp_smul]
    exact (mul_eq_zero.1 this).resolve_left (exp_ne_zero _)
  have := hc.fourierInv_fourier_eq hi (by rw [z]; exact integrable_zero _ _ _)
  rw [z] at this
  apply h0
  rw [← this]; funext w; simp [Real.fourierInv_eq]
end SymplecticTransfer.HeightCountXiIntegral
namespace SymplecticTransfer
open HeightCountXiIntegral
theorem tK : LocalDataObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 _ _ b0 ℒ φ M pk _ ς hς
  obtain ⟨-, h1, C, h2⟩ := pk.hA
  have hre : ∀ τ : ℝ, b0 + 1 < ((1 : ℤ) : ℝ) * (ς + τ * I : ℂ).re := fun τ => by simpa using hς
  obtain ⟨c1, c2, c3⟩ := tprod_continuous_ne_zero_norm_le ((summable_residueCard_rpow_neg_subtype _ (σ := 2) one_lt_two).mul_left C)
    (l := fun v (τ : ℝ) => pk.ℓA v (ς + τ * I))
    (fun v => (h1 v).continuousOn.comp_continuous (by fun_prop) hre)
    (fun v τ => (h2 v _ (hre τ)).2) fun v τ => (h2 v _ (hre τ)).1
  have hp := fun v => LocalFactorsTheory.laurentEntire _ _ (one_lt_residueCard₇ _) (pk.hp v).1
  choose B hB using fun v => (hp v).2.2 ς ς
  have cp : Continuous fun τ : ℝ => ∏ v ∈ pk.T, pk.p v (ς + τ * I) :=
    continuous_finsetProd _ fun v _ => (hp v).1.continuous.comp (by fun_prop)
  have cg : Continuous fun τ : ℝ => cexp ((ς + τ * I) ^ 2) * (∏ v ∈ pk.T, pk.p v (ς + τ * I)) *
      ∏' v, pk.ℓA v (ς + τ * I) := (Continuous.mul (by fun_prop) cp).mul c1
  refine (mellin_ne cg ?_ ?_ ς).imp fun u h =>
    ⟨h.1, mul_ne_zero (inv_ne_zero (by simp [Real.pi_ne_zero])) h.2⟩
  · have i0 : Integrable fun τ : ℝ => cexp ((ς + τ * I) ^ 2) := by
      refine Integrable.mono' ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp (ς ^ 2)))
        (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun τ => le_of_eq ?_)
      rw [norm_exp, ← Real.exp_add]; congr 1; simp [sq]; ring
    refine (i0.mul_bdd cp.aestronglyMeasurable (c := ∏ v ∈ pk.T, B v)
      (Eventually.of_forall fun τ => ?_)).mul_bdd c1.aestronglyMeasurable (Eventually.of_forall c3)
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hB v _ (by simp) (by simp)
  · obtain ⟨τ, hτ⟩ := ((eventually_all_finset pk.T).2 fun v _ =>
      line_ne (hp v).1 (pk.hp v).2.1 ς).exists
    exact fun e => mul_ne_zero (mul_ne_zero (exp_ne_zero _) (Finset.prod_ne_zero_iff.2 hτ)) (c2 τ)
      (congrFun e τ)
end SymplecticTransfer

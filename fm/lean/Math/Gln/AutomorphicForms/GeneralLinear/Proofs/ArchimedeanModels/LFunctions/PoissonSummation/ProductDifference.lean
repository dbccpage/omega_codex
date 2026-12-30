import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonSummationSchwartzBound
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker

theorem tl (x : ℕ → ℂ) (q : ℂ) (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ‖x m - q‖ ≤ ε) : Tendsto x atTop (𝓝 q) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  exact ⟨N, fun m hm => by rw [dist_eq_norm]; linarith [hN m hm]⟩

theorem lim_glue (hlim : ArchimedeanWhittakerIntegrals.St_lim) (E : ℕ → ℂ → ℂ) (hE : ∀ m, IsEntireBoundedInStrips (E m)) (σ₁ : ℝ) (R R' : ℕ → ℂ → ℂ) (Q Q' : ℂ → ℂ)
    (ha : ∀ m s, σ₁ < s.re → E m s = R m s ∧ E m (1 - s) = R' m s)
    (hb : ∀ σ, σ₁ < σ → ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ s : ℂ, s.re = σ → ‖R m s - Q s‖ ≤ ε ∧ ‖R' m s - Q' s‖ ≤ ε) :
    ∃ I, IsEntireBoundedInStrips I ∧ ∀ s, σ₁ < s.re → I s = Q s ∧ I (1 - s) = Q' s := by
  obtain ⟨E', hB, hu⟩ := hlim E (|σ₁| + 1) hE (fun σ hσ ε hε => by
    by_cases h0 : 0 ≤ σ
    · rw [abs_of_nonneg h0] at hσ
      have h1 : σ₁ < σ := by linarith [le_abs_self σ₁]
      obtain ⟨N, hN⟩ := hb σ h1 (ε / 2) (by positivity)
      refine ⟨N, fun m hm m' hm' y => ?_⟩
      have hs : ((σ : ℂ) + y * I).re = σ := by simp
      rw [(ha m _ (by rw [hs]; exact h1)).1, (ha m' _ (by rw [hs]; exact h1)).1]
      have e : R m (σ + y * I) - R m' (σ + y * I) = (R m (σ + y * I) - Q (σ + y * I)) - (R m' (σ + y * I) - Q (σ + y * I)) := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith [(hN m hm _ hs).1, (hN m' hm' _ hs).1])
    · rw [abs_of_neg (not_le.1 h0)] at hσ
      have h1 : σ₁ < 1 - σ := by linarith [le_abs_self σ₁]
      obtain ⟨N, hN⟩ := hb (1 - σ) h1 (ε / 2) (by positivity)
      refine ⟨N, fun m hm m' hm' y => ?_⟩
      have hs : (1 - ((σ : ℂ) + y * I)).re = 1 - σ := by simp
      have e0 : ((σ : ℂ) + y * I) = 1 - (1 - ((σ : ℂ) + y * I)) := by ring
      rw [e0, (ha m _ (by rw [hs]; exact h1)).2, (ha m' _ (by rw [hs]; exact h1)).2]
      set t := 1 - ((σ : ℂ) + y * I)
      have e : R' m t - R' m' t = (R' m t - Q' t) - (R' m' t - Q' t) := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith [(hN m hm _ hs).2, (hN m' hm' _ hs).2]))
  refine ⟨E', hB, fun s hs => ⟨?_, ?_⟩⟩
  · have t1 : Tendsto (fun m => E m s) atTop (𝓝 (E' s)) := (hu s.re s.re).tendsto_at ⟨le_rfl, le_rfl⟩
    have t2 : Tendsto (fun m => E m s) atTop (𝓝 (Q s)) := tl _ _ fun ε hε => by
      obtain ⟨N, hN⟩ := hb s.re hs ε hε
      exact ⟨N, fun m hm => by rw [(ha m s hs).1]; exact (hN m hm s rfl).1⟩
    exact tendsto_nhds_unique t1 t2
  · have t1 : Tendsto (fun m => E m (1 - s)) atTop (𝓝 (E' (1 - s))) := (hu (1 - s).re (1 - s).re).tendsto_at ⟨le_rfl, le_rfl⟩
    have t2 : Tendsto (fun m => E m (1 - s)) atTop (𝓝 (Q' s)) := tl _ _ fun ε hε => by
      obtain ⟨N, hN⟩ := hb s.re hs ε hε
      exact ⟨N, fun m hm => by rw [(ha m s hs).2]; exact (hN m hm s rfl).2⟩
    exact tendsto_nhds_unique t1 t2

theorem prod_bd {ι : Type} (s : Finset ι) (b : ι → ℂ) (B : ℝ) (hb : ∀ i, ‖b i‖ ≤ B) : ‖∏ i ∈ s, b i‖ ≤ B ^ s.card := by
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hb i).trans (by rw [Finset.prod_const])

theorem prod_diff {ι : Type} (s : Finset ι) (a b : ι → ℂ) (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 ≤ ε) (ha : ∀ i, ‖a i‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B)
    (hd : ∀ i, ‖a i - b i‖ ≤ ε) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ s.card * B ^ s.card * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i = a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ B * (s.card * B ^ s.card * ε) := mul_le_mul (ha j) ih (norm_nonneg _) (by linarith)
    have h2 : ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ ≤ ε * B ^ s.card := mul_le_mul (hd j) (prod_bd s b B hb) (norm_nonneg _) hε
    have h3 : ε * B ^ s.card ≤ ε * B ^ (s.card + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.le_succ _)) hε
    push_cast
    have e2 : ((s.card : ℝ) + 1) * B ^ (s.card + 1) * ε = B * (s.card * B ^ s.card * ε) + ε * B ^ (s.card + 1) := by ring
    rw [e2]
    linarith

end GeneralLinearForms.Proofs₂.PoissonSummationSchwartzBound

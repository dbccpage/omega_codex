import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.FourierInversion
set_option autoImplicit false
open MeasureTheory Complex Real
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW

lemma st_deriv_bd (k : ℕ) : ∃ M, ∀ x, |iteratedDeriv k smoothTransition x| ≤ M := by
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc
    ((smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv k (by exact_mod_cast le_top)).continuousOn
    (s := Set.Icc (0:ℝ) 1)
  refine ⟨max M 1, fun x => ?_⟩
  rcases lt_or_ge x 0 with h | h
  · have : smoothTransition =ᶠ[nhds x] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.iteratedDeriv_eq]
    rcases k with _ | k
    · simp
    · rw [iteratedDeriv_const]; simp
  rcases le_or_gt x 1 with h' | h'
  · have := hM x ⟨h, h'⟩
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_max_left _ _)
  · have : smoothTransition =ᶠ[nhds x] fun _ => (1:ℝ) := by
      filter_upwards [Ioi_mem_nhds h'] with y hy
      exact smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.iteratedDeriv_eq]
    rcases k with _ | k
    · simp
    · rw [iteratedDeriv_const]; simp

def kern (a₁ c₁ a₂ c₂ : ℝ) (ν : ℝ) : ℝ := smoothTransition (a₁ * ν + c₁) * smoothTransition (c₂ - a₂ * ν)
def complexSmoothBump (a₁ c₁ a₂ c₂ : ℝ) (ν : ℝ) : ℂ := (kern a₁ c₁ a₂ c₂ ν : ℂ)

lemma contDiff_smoothTransition_top : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff

lemma contDiff_smoothBump (a₁ c₁ a₂ c₂ : ℝ) : ContDiff ℝ ∞ (kern a₁ c₁ a₂ c₂) := by
  unfold kern
  exact (contDiff_smoothTransition_top.comp (by fun_prop)).mul (contDiff_smoothTransition_top.comp (by fun_prop))

lemma contDiff_complexSmoothBump (a₁ c₁ a₂ c₂ : ℝ) : ContDiff ℝ ∞ (complexSmoothBump a₁ c₁ a₂ c₂) := by
  unfold complexSmoothBump
  exact ofRealCLM.contDiff.comp (contDiff_smoothBump a₁ c₁ a₂ c₂)

lemma d1 (a c : ℝ) (k : ℕ) (ν : ℝ) :
    iteratedDeriv k (fun ν => smoothTransition (a * ν + c)) ν = a ^ k * iteratedDeriv k smoothTransition (a * ν + c) := by
  have h1 := iteratedDeriv_comp_const_mul (n := k) (f := fun y => smoothTransition (y + c))
    ((contDiff_smoothTransition_top.comp (by fun_prop)).of_le (by exact_mod_cast le_top)) a
  have h2 : iteratedDeriv k (fun y => smoothTransition (y + c)) = fun y => iteratedDeriv k smoothTransition (y + c) :=
    iteratedDeriv_comp_add_const _ _ _
  rw [show (fun ν => smoothTransition (a * ν + c)) = fun ν => (fun y => smoothTransition (y + c)) (a * ν) from rfl, h1, h2]

lemma d2 (a c : ℝ) (k : ℕ) (ν : ℝ) :
    iteratedDeriv k (fun ν => smoothTransition (c - a * ν)) ν = (-a) ^ k * iteratedDeriv k smoothTransition (c - a * ν) := by
  have h := d1 (-a) c k ν
  have e : (fun ν => smoothTransition (c - a * ν)) = fun ν => smoothTransition (-a * ν + c) := by
    ext ν; ring_nf
  rw [e, h]; ring_nf

lemma kern_deriv (k : ℕ) : ∃ C, ∀ a₁ c₁ a₂ c₂ ν, |a₁| ≤ 4 → |a₂| ≤ 4 →
    |iteratedDeriv k (kern a₁ c₁ a₂ c₂) ν| ≤ C := by
  choose M hM using st_deriv_bd
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (4 ^ j * M j) * (4 ^ (k - j) * M (k - j)), ?_⟩
  intro a₁ c₁ a₂ c₂ ν h1 h2
  have hM0 : ∀ j, 0 ≤ M j := fun j => (abs_nonneg _).trans (hM j 0)
  have hp := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) (f := fun ν => smoothTransition (a₁ * ν + c₁))
    (g := fun ν => smoothTransition (c₂ - a₂ * ν)) (contDiff_smoothTransition_top.comp (by fun_prop)) (contDiff_smoothTransition_top.comp (by fun_prop)) ν
    (n := k) (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hp
  unfold kern
  refine hp.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [d1, d2, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg]
  have e1 : |a₁| ^ j * |iteratedDeriv j smoothTransition (a₁ * ν + c₁)| ≤ 4 ^ j * M j :=
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 j) (hM j _) (abs_nonneg _) (by positivity)
  have e2 : |a₂| ^ (k - j) * |iteratedDeriv (k - j) smoothTransition (c₂ - a₂ * ν)| ≤ 4 ^ (k - j) * M (k - j) :=
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h2 _) (hM _ _) (abs_nonneg _) (by positivity)
  have e3 : (0:ℝ) ≤ 4 ^ j * M j := mul_nonneg (by positivity) (hM0 _)
  have hc : (0 : ℝ) ≤ k.choose j := by positivity
  calc (k.choose j : ℝ) * (|a₁| ^ j * |iteratedDeriv j smoothTransition (a₁ * ν + c₁)|) *
        (|a₂| ^ (k - j) * |iteratedDeriv (k - j) smoothTransition (c₂ - a₂ * ν)|)
      ≤ (k.choose j : ℝ) * (4 ^ j * M j) * (4 ^ (k - j) * M (k - j)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left e1 hc) e2 (by positivity)
        exact mul_nonneg hc (mul_nonneg (by positivity) (hM0 _))

lemma norm_iteratedDeriv_complexSmoothBump (a₁ c₁ a₂ c₂ : ℝ) (k : ℕ) (ν : ℝ) :
    ‖iteratedDeriv k (complexSmoothBump a₁ c₁ a₂ c₂) ν‖ = |iteratedDeriv k (kern a₁ c₁ a₂ c₂) ν| := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact LinearIsometry.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) ofRealLI (contDiff_smoothBump a₁ c₁ a₂ c₂).contDiffAt
    (by exact_mod_cast le_top)

lemma exists_norm_iteratedDeriv_complexSmoothBump_le (L : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a₁ c₁ a₂ c₂, |a₁| ≤ 4 → |a₂| ≤ 4 → ∀ k ≤ L, ∀ ν,
    ‖iteratedDeriv k (complexSmoothBump a₁ c₁ a₂ c₂) ν‖ ≤ C := by
  choose C hC using kern_deriv
  have hC0 : ∀ k, 0 ≤ C k := fun k => (abs_nonneg _).trans (hC k 1 0 1 0 0 (by norm_num) (by norm_num))
  refine ⟨∑ k ∈ Finset.range (L + 1), C k, Finset.sum_nonneg fun k _ => hC0 k, ?_⟩
  intro a₁ c₁ a₂ c₂ h1 h2 k hk ν
  rw [norm_iteratedDeriv_complexSmoothBump]
  refine (hC k a₁ c₁ a₂ c₂ ν h1 h2).trans ?_
  exact Finset.single_le_sum (f := C) (fun k _ => hC0 k) (Finset.mem_range.mpr (by omega))

lemma kern_supp (a₁ c₁ a₂ c₂ : ℝ) (h1 : 0 < a₁) (h2 : 0 < a₂) :
    tsupport (complexSmoothBump a₁ c₁ a₂ c₂) ⊆ Set.Icc (-c₁ / a₁) (c₂ / a₂) := by
  apply closure_minimal _ isClosed_Icc
  intro ν hν
  rw [Function.mem_support] at hν
  have hne : kern a₁ c₁ a₂ c₂ ν ≠ 0 := fun h => hν (by simp [complexSmoothBump, h])
  unfold kern at hne
  have p1 : 0 < a₁ * ν + c₁ := by
    by_contra h; exact hne (by rw [smoothTransition.zero_of_nonpos (not_lt.mp h)]; ring)
  have p2 : 0 < c₂ - a₂ * ν := by
    by_contra h; exact hne (by rw [smoothTransition.zero_of_nonpos (not_lt.mp h)]; ring)
  constructor
  · rw [div_le_iff₀ h1]; linarith
  · rw [le_div_iff₀ h2]; linarith


lemma kern_hat (L : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a₁ c₁ a₂ c₂, 1 ≤ a₁ → a₁ ≤ 4 → 1 ≤ a₂ → a₂ ≤ 4 → -c₁ / a₁ ≤ c₂ / a₂ →
    ∀ θ : ℝ, ‖hat (complexSmoothBump a₁ c₁ a₂ c₂) (θ * I)‖ * (1 + |θ|) ^ L ≤ C * (c₂ / a₂ + c₁ / a₁) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedDeriv_complexSmoothBump_le L
  refine ⟨2 ^ L * C, by positivity, ?_⟩
  intro a₁ c₁ a₂ c₂ h1 h1' h2 h2' hab θ
  have := hat_decay (complexSmoothBump a₁ c₁ a₂ c₂) (contDiff_complexSmoothBump _ _ _ _) _ _ C L hab (kern_supp _ _ _ _ (by linarith) (by linarith))
    (hC a₁ c₁ a₂ c₂ (by rw [abs_of_pos (by linarith)]; exact h1') (by rw [abs_of_pos (by linarith)]; exact h2')) θ
  calc _ ≤ 2 ^ L * ((c₂ / a₂ - -c₁ / a₁) * C) := this
    _ = 2 ^ L * C * (c₂ / a₂ + c₁ / a₁) := by ring

lemma kern_inv (a₁ c₁ a₂ c₂ : ℝ) (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂) (h1' : a₁ ≤ 4) (h2' : a₂ ≤ 4) (hab : -c₁ / a₁ ≤ c₂ / a₂) (ν : ℝ) :
    ∫ θ : ℝ, exp (-((ν : ℂ) * (θ * I))) * hat (complexSmoothBump a₁ c₁ a₂ c₂) (θ * I) = 2 * π * complexSmoothBump a₁ c₁ a₂ c₂ ν := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedDeriv_complexSmoothBump_le 2
  exact hat_inv _ (contDiff_complexSmoothBump _ _ _ _) _ _ C hab (kern_supp _ _ _ _ (by linarith) (by linarith))
    (hC a₁ c₁ a₂ c₂ (by rw [abs_of_pos (by linarith)]; exact h1') (by rw [abs_of_pos (by linarith)]; exact h2')) ν


lemma kern_hat_int (a₁ c₁ a₂ c₂ : ℝ) (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂) (h1' : a₁ ≤ 4) (h2' : a₂ ≤ 4)
    (hab : -c₁ / a₁ ≤ c₂ / a₂) : Integrable (fun θ : ℝ => hat (complexSmoothBump a₁ c₁ a₂ c₂) (θ * I)) := by
  obtain ⟨C, hC0, hC⟩ := kern_hat 2
  have hi : Integrable (complexSmoothBump a₁ c₁ a₂ c₂) := by
    simpa using integrable_iteratedDeriv _ (contDiff_complexSmoothBump a₁ c₁ a₂ c₂) _ _ (kern_supp _ _ _ _ (by linarith) (by linarith)) 0
  have hc : Continuous (fun θ : ℝ => hat (complexSmoothBump a₁ c₁ a₂ c₂) (θ * I)) := by
    simp_rw [hat_eq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hi).comp (by fun_prop)
  have hg : Integrable (fun θ : ℝ => (C * (c₂ / a₂ + c₁ / a₁)) * (1 + ‖θ‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (by simp)).const_mul _
  refine hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
  have h := hC a₁ c₁ a₂ c₂ h1 h1' h2 h2' hab θ
  have hpos : 0 < 1 + ‖θ‖ := by positivity
  rw [Real.rpow_neg hpos.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.norm_eq_abs]
  exact h

end ArtinGaloisProofs.CutoffOperatorEstimate

import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.TermIdentity
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology ContDiff
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

def ComplexSmoothTransition (x : ℝ) : ℂ := (Real.smoothTransition x : ℝ)

lemma contDiff_complexSmoothTransition : ContDiff ℝ 2 ComplexSmoothTransition := Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

lemma Sc_le (x : ℝ) : ‖ComplexSmoothTransition x‖ ≤ 1 := by
  rw [ComplexSmoothTransition, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma Sc_deriv_supp : tsupport (deriv ComplexSmoothTransition) ⊆ Icc (0 : ℝ) 1 := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  rw [Function.mem_support] at hx
  by_contra hh
  refine hx ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hh
  rcases hh with hh | hh
  · have : ComplexSmoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds hh] with y hy
      simp [ComplexSmoothTransition, Real.smoothTransition.zero_of_nonpos (le_of_lt (show y < 0 from hy))]
    rw [this.deriv_eq, deriv_const]
  · have : ComplexSmoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
      filter_upwards [Ioi_mem_nhds hh] with y hy
      simp [ComplexSmoothTransition, Real.smoothTransition.one_of_one_le (le_of_lt (show 1 < y from hy))]
    rw [this.deriv_eq, deriv_const]

lemma Sc_bd : ∃ K : ℝ, ∀ k ≤ 2, ∀ x, ‖iteratedDeriv k ComplexSmoothTransition x‖ ≤ K := by
  have hc : HasCompactSupport (deriv ComplexSmoothTransition) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport _).trans Sc_deriv_supp)
  obtain ⟨K1, h1⟩ := (contDiff_complexSmoothTransition.continuous_deriv (by norm_num)).bounded_above_of_compact_support hc
  obtain ⟨K2, h2⟩ := ((contDiff_complexSmoothTransition.deriv' (n := 1)).continuous_deriv le_rfl).bounded_above_of_compact_support hc.deriv
  refine ⟨max 1 (max K1 K2), fun k hk x => ?_⟩
  interval_cases k
  · rw [iteratedDeriv_zero]; exact le_trans (Sc_le x) (le_max_left _ _)
  · simpa [iteratedDeriv_one] using le_max_of_le_right (le_max_of_le_left (h1 x))
  · simpa [iteratedDeriv_succ, iteratedDeriv_zero] using le_max_of_le_right (le_max_of_le_right (h2 x))

lemma step_mul_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ (a b : ℝ), ∀ k ≤ 2, ∀ ν, ‖iteratedDeriv k (fun ν => ComplexSmoothTransition (ν + a) * ComplexSmoothTransition (b - ν)) ν‖ ≤ K := by
  obtain ⟨K, hK⟩ := Sc_bd
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0 (by norm_num) 0)
  refine ⟨4 * (K * K), by positivity, fun a b k hk ν => ?_⟩
  have c1 : ContDiff ℝ 2 (fun ν : ℝ => ComplexSmoothTransition (ν + a)) := contDiff_complexSmoothTransition.comp (contDiff_id.add contDiff_const)
  have c2 : ContDiff ℝ 2 (fun ν : ℝ => ComplexSmoothTransition (b - ν)) := contDiff_complexSmoothTransition.comp (contDiff_const.sub contDiff_id)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_mul_le c1 c2 ν (by exact_mod_cast hk)).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun m => (k.choose m : ℝ) * (K * K)) fun m hm => ?_) ?_
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) hK0) (Nat.cast_nonneg _)
    · rw [iteratedDeriv_comp_add_const]
      exact hK m (by simp at hm; omega) _
    · rw [iteratedDeriv_comp_const_sub]
      simpa [norm_smul] using hK (k - m) (by omega) (b - ν)
  · rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
      _ = 4 := by norm_num

lemma ηlo_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : Base) (W : TowerWithFamilies B) (i : W.Fam), 1 ≤ W.T i → ∀ x t : ℝ, |x| ≤ W.ι i + σ W → 0 ≤ σ W →
    ‖hat (ηlo W i) ((x : ℂ) + t * I)‖ ≤
      K * Real.exp ((W.ι i + σ W) * ((2 * aa B + 4) * (W.N * W.𝓛 i) + 2)) * ((2 * aa B + 4) * (W.N * W.𝓛 i) + 2) * w1 t := by
  obtain ⟨K, hK0, hK⟩ := step_mul_bd
  refine ⟨2 * K, by positivity, fun B W i hT x t hx hσ => ?_⟩
  have hlX : lX W i = W.N * W.𝓛 i := by
    simp only [lX, TowerWithFamilies.X, TowerWithFamilies.𝓛]; rw [Real.log_pow]
  have h𝓛 : 0 ≤ (W.N : ℝ) * W.𝓛 i := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hT)
  set a : ℝ := (2 * aa B + 3) * lX W i + 1 with ha
  set b : ℝ := 1 + lX W i / 20 with hb
  have he : ηlo W i = fun ν => ComplexSmoothTransition (ν + a) * ComplexSmoothTransition (b - ν) := by
    funext ν
    simp only [ηlo, ComplexSmoothTransition, η₀, ← Complex.ofReal_mul, ha, hb]
    ring_nf
  have ha0 : 0 ≤ a := by rw [ha, hlX]; positivity
  have hb0 : 0 ≤ b := by rw [hb, hlX]; positivity
  have hab : a + b ≤ (2 * aa B + 4) * (W.N * W.𝓛 i) + 2 := by rw [ha, hb, hlX]; nlinarith
  have hs : tsupport (ηlo W i) ⊆ Icc (-a) b := by
    refine closure_minimal (fun ν hν => ?_) isClosed_Icc
    rw [Function.mem_support, he] at hν
    by_contra hh
    refine hν ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hh
    rcases hh with hh | hh
    · simp [ComplexSmoothTransition, Real.smoothTransition.zero_of_nonpos (show ν + a ≤ 0 by linarith)]
    · simp [ComplexSmoothTransition, Real.smoothTransition.zero_of_nonpos (show b - ν ≤ 0 by linarith)]
  have hcd : ContDiff ℝ 2 (ηlo W i) := by
    rw [he]; exact (contDiff_complexSmoothTransition.comp (contDiff_id.add contDiff_const)).mul (contDiff_complexSmoothTransition.comp (contDiff_const.sub contDiff_id))
  set D : ℝ := (2 * aa B + 4) * (W.N * W.𝓛 i) + 2
  have hι : 0 ≤ W.ι i + σ W := le_trans (abs_nonneg _) hx
  have hM : ∀ k ≤ 2, ∀ ν, ‖iteratedDeriv k (ηlo W i) ν‖ ≤ K := fun k hk ν => he ▸ hK a b k hk ν
  refine (hat_decay (by linarith) hcd hs hM x t (E := Real.exp ((W.ι i + σ W) * D)) fun ν hν => ?_).trans ?_
  · refine Real.exp_le_exp.2 (le_trans (le_abs_self _) ?_)
    rw [abs_mul]
    refine mul_le_mul hx (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) hι <;> linarith [hν.1, hν.2]
  · refine mul_le_mul_of_nonneg_right ?_ (w1_nonneg _)
    calc 2 * (K * Real.exp ((W.ι i + σ W) * D) * (b - -a)) = 2 * K * Real.exp ((W.ι i + σ W) * D) * (a + b) := by ring
      _ ≤ 2 * K * Real.exp ((W.ι i + σ W) * D) * D := by gcongr

end ArtinGaloisProofs.EmptyConfigurationTerm

import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.dec
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000
section loc
open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def RightTranslationFactor (ν : Fin n → ℝ) (x : G 𝕜 n) : ℝ := ∏ a, (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ |(dk 𝕜 : ℝ) * (ν a + (rhoB n a).re)|
theorem one_le_bound_sq (x : G 𝕜 n) : 1 ≤ ArchimedeanWhittakerTheory.Jac.Bd x ^ 2 := one_le_pow₀ (ArchimedeanWhittakerTheory.Jac.Bd_ge x)
theorem Fp_pos (ν : Fin n → ℝ) (x : G 𝕜 n) : 0 < RightTranslationFactor ν x :=
  Finset.prod_pos fun a _ => Real.rpow_pos_of_pos (by linarith [one_le_bound_sq x]) _
theorem Fp_cont (ν : Fin n → ℝ) : Continuous (RightTranslationFactor (𝕜 := 𝕜) ν) := by
  unfold RightTranslationFactor
  refine continuous_finsetProd _ fun a _ => ?_
  exact (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.Bd_cont.pow 2).rpow_const fun x => Or.inl (by
    have := one_le_bound_sq x
    simp only [Pi.pow_apply]
    linarith)
theorem ph_pos₂ (ν : Fin n → ℝ) (g : G 𝕜 n) : 0 < ph ν g := Finset.prod_pos fun a _ => Real.rpow_pos_of_pos (B.iwasawaDiag_pos g a) _
theorem localGauge_mul_le (ν : Fin n → ℝ) (g x : G 𝕜 n) : ph ν (g * x) ≤ RightTranslationFactor ν x * ph ν g := by
  unfold ph RightTranslationFactor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun a _ => Real.rpow_nonneg (B.iwasawaDiag_pos _ a).le _) fun a _ => ?_
  exact ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.rpow_le_rpow_abs_mul_rpow _ (B.iwasawaDiag_pos g a) (B.iwasawaDiag_pos _ a) (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.dI_mul_le_Bd_sq_mul g x a) (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.dI_le_Bd_sq_mul_dI_mul g x a) (one_le_bound_sq x)
theorem localGauge_le_polynomial (ν : Fin n → ℝ) : ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ g : G 𝕜 n, ph ν g ≤ C * (1 + ‖g.val‖ + ‖(g⁻¹).val‖) ^ r := by
  obtain ⟨D, D1, hD⟩ := ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.dI_and_inv_dI_le_linear (𝕜 := 𝕜) (n := n)
  set t : Fin n → ℝ := fun a => (dk 𝕜 : ℝ) * (ν a + (rhoB n a).re) with ht
  set k : Fin n → ℕ := fun a => ⌈|t a|⌉₊ with hk
  refine ⟨∏ a, D ^ k a, ∑ a, k a, Finset.prod_nonneg fun a _ => by positivity, fun g => ?_⟩
  set H := 1 + ‖g.val‖ + ‖(g⁻¹).val‖ with hH
  have H1 : 1 ≤ H := by
    have := norm_nonneg g.val
    have := norm_nonneg (g⁻¹).val
    linarith
  have DH : 1 ≤ D * H := one_le_mul_of_one_le_of_one_le D1 H1
  have one : ∀ a, dI g a ^ t a ≤ D ^ k a * H ^ k a := fun a => by
    have p := B.iwasawaDiag_pos g a
    obtain ⟨u1, u2⟩ := hD g a
    have s1 : dI g a ^ t a ≤ (D * H) ^ |t a| := by
      rcases le_total 0 (t a) with h | h
      · rw [abs_of_nonneg h]
        exact Real.rpow_le_rpow p.le u1 h
      · rw [abs_of_nonpos h, show dI g a ^ t a = (dI g a)⁻¹ ^ (-t a) by
          rw [Real.inv_rpow p.le, Real.rpow_neg p.le, inv_inv]]
        exact Real.rpow_le_rpow (inv_pos.2 p).le u2 (by linarith)
    refine s1.trans ?_
    rw [← mul_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le DH (Nat.le_ceil _)
  unfold ph
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun a _ => Real.rpow_nonneg (B.iwasawaDiag_pos g a).le _) fun a _ => one a
end loc
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def TranslationFactorAllPlaces (c : Par K m) (x : ArchimedeanGL₃ K m) : ℝ := (∏ w, RightTranslationFactor (fun i => (c.1 w i.rev).re) (x.1 w)) *
  ∏ w, RightTranslationFactor (fun i => (c.2 w i.rev).re) (x.2 w)
theorem zero_lt_FI (c : Par K m) (x) : 0 < TranslationFactorAllPlaces c x :=
  mul_pos (Finset.prod_pos fun _ _ => Fp_pos _ _) (Finset.prod_pos fun _ _ => Fp_pos _ _)
theorem continuous_FI (c : Par K m) : Continuous (TranslationFactorAllPlaces c) := by
  unfold TranslationFactorAllPlaces
  refine Continuous.mul (continuous_finsetProd _ fun w _ => ?_) (continuous_finsetProd _ fun w _ => ?_)
  · exact (Fp_cont _).comp ((continuous_apply w).comp continuous_fst)
  · exact (Fp_cont _).comp ((continuous_apply w).comp continuous_snd)
theorem archimedeanGauge_pos₂ (c : Par K m) (g) : 0 < phI c g :=
  mul_pos (Finset.prod_pos fun _ _ => ph_pos₂ _ _) (Finset.prod_pos fun _ _ => ph_pos₂ _ _)
theorem archimedeanGauge_mul_le (c : Par K m) (g x : ArchimedeanGL₃ K m) : phI c (g * x) ≤ TranslationFactorAllPlaces c x * phI c g := by
  unfold phI TranslationFactorAllPlaces
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => (ph_pos₂ _ _).le) fun w _ => localGauge_mul_le _ _ _)
    (Finset.prod_le_prod₀ (fun _ _ => (ph_pos₂ _ _).le) fun w _ => localGauge_mul_le _ _ _)
    (Finset.prod_nonneg fun _ _ => (ph_pos₂ _ _).le)
    (Finset.prod_nonneg fun _ _ => mul_nonneg (Fp_pos _ _).le (ph_pos₂ _ _).le)
theorem realPlace_size_le_height (g : ArchimedeanGL₃ K m) (w) : 1 + ‖(g.1 w).val‖ + ‖((g.1 w)⁻¹).val‖ ≤ ht g := by
  have h1 : ‖(g.1 w).val‖ ≤ ‖rI g‖ := (norm_le_pi_norm (rI g).1 w).trans (norm_fst_le (rI g))
  have h2 : ‖((g.1 w)⁻¹).val‖ ≤ ‖rI g⁻¹‖ := (norm_le_pi_norm (rI g⁻¹).1 w).trans (norm_fst_le (rI g⁻¹))
  unfold ht; linarith
theorem loc2 (g : ArchimedeanGL₃ K m) (w) : 1 + ‖(g.2 w).val‖ + ‖((g.2 w)⁻¹).val‖ ≤ ht g := by
  have h1 : ‖(g.2 w).val‖ ≤ ‖rI g‖ := (norm_le_pi_norm (rI g).2 w).trans (norm_snd_le (rI g))
  have h2 : ‖((g.2 w)⁻¹).val‖ ≤ ‖rI g⁻¹‖ := (norm_le_pi_norm (rI g⁻¹).2 w).trans (norm_snd_le (rI g⁻¹))
  unfold ht; linarith
theorem archimedeanGauge_le_height_pow (c : Par K m) : ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ g, phI c g ≤ C * ht g ^ r := by
  choose C₁ r₁ h₁ H₁ using fun w => localGauge_le_polynomial (𝕜 := ℝ) (fun i : Fin m => (c.1 w i.rev).re)
  choose C₂ r₂ h₂ H₂ using fun w => localGauge_le_polynomial (𝕜 := ℂ) (fun i : Fin m => (c.2 w i.rev).re)
  refine ⟨(∏ w, C₁ w) * ∏ w, C₂ w, (∑ w, r₁ w) + ∑ w, r₂ w,
    mul_nonneg (Finset.prod_nonneg fun w _ => h₁ w) (Finset.prod_nonneg fun w _ => h₂ w), fun g => ?_⟩
  have e : (∏ w, C₁ w) * (∏ w, C₂ w) * ht g ^ ((∑ w, r₁ w) + ∑ w, r₂ w) =
      (∏ w, C₁ w * ht g ^ r₁ w) * ∏ w, C₂ w * ht g ^ r₂ w := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]
    ring
  have hp := (ht_pos g).le
  rw [e]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => (ph_pos₂ _ _).le) fun w _ => ?_)
    (Finset.prod_le_prod₀ (fun _ _ => (ph_pos₂ _ _).le) fun w _ => ?_)
    (Finset.prod_nonneg fun _ _ => (ph_pos₂ _ _).le)
    (Finset.prod_nonneg fun w _ => mul_nonneg (h₁ w) (pow_nonneg hp _))
  · refine (H₁ w (g.1 w)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (realPlace_size_le_height g w) _) (h₁ w))
    have := norm_nonneg (g.1 w).val
    have := norm_nonneg ((g.1 w)⁻¹).val
    linarith
  · refine (H₂ w (g.2 w)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (loc2 g w) _) (h₂ w))
    have := norm_nonneg (g.2 w).val
    have := norm_nonneg ((g.2 w)⁻¹).val
    linarith
theorem rk_base (ν : Measure (ArchimedeanGL₃ K m)) [ν.IsHaarMeasure] (c : Par K m) {a : ArchimedeanMatrixAlgebra₂ K m → ℂ}
    (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).Test a) : ∃ C : ℝ, ∀ (W : ArchimedeanGL₃ K m → ℂ) (M : ℝ), Continuous W →
      (∀ g, ‖W g‖ ≤ M * phI c g) → ∀ g, ‖RightConvolution₃ ν (fun x => a (rI x)) W g‖ ≤ C * M * phI c g := by
  have cA : Continuous fun x : ArchimedeanGL₃ K m => a (rI x) := ha.cont
  have hi : Integrable (fun x : ArchimedeanGL₃ K m => ‖a (rI x)‖ * TranslationFactorAllPlaces c x) ν :=
    (cA.norm.mul (continuous_FI c)).integrable_of_hasCompactSupport (ha.2.norm.mul_right (f' := TranslationFactorAllPlaces c))
  refine ⟨∫ x, ‖a (rI x)‖ * TranslationFactorAllPlaces c x ∂ν, fun W M cW hW g => ?_⟩
  have M0 : 0 ≤ M := by
    have h1 := (norm_nonneg _).trans (hW 1)
    exact nonneg_of_mul_nonneg_left h1 (archimedeanGauge_pos₂ c 1)
  have hb := norm_integral_le_of_norm_le (μ := ν) (f := fun x => a (rI x) * W (g * x))
    (hi.mul_const (M * phI c g)) (.of_forall fun x => ?_)
  · rw [integral_mul_const] at hb
    rw [mul_assoc]
    exact hb
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖W (g * x)‖ ≤ M * phI c (g * x) := hW _
      _ ≤ M * (TranslationFactorAllPlaces c x * phI c g) := mul_le_mul_of_nonneg_left (archimedeanGauge_mul_le c g x) M0
      _ = _ := by ring
end ArchimedeanWhittakerTheory.dec

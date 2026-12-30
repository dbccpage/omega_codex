import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.PolynomialGrowth
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.SchwartzSlices
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
import Gln.Functoriality.SmallRank.Parts.Part04
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.ApproximateIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GodementUniformBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (UniT)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
open Real in
theorem exp_split {ν A : ℝ} (h : |ν| ≤ A) (y : ℝ) : exp (ν * y) ≤ exp (A * y) + exp (-A * y) := by
  have ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total 0 y with c | c
  · have : exp (ν * y) ≤ exp (A * y) := exp_le_exp.2 (by nlinarith)
    linarith [exp_pos (-A * y)]
  · have : exp (ν * y) ≤ exp (-A * y) := exp_le_exp.2 (by nlinarith)
    linarith [exp_pos (A * y)]
theorem rpow_le_rpow_add_rpow {x a b c : ℝ} (hx : 0 < x) (h1 : a ≤ b) (h2 : b ≤ c) : x ^ b ≤ x ^ a + x ^ c := by
  rcases le_total 1 x with k | k
  · linarith [Real.rpow_le_rpow_of_exponent_le k h2, Real.rpow_pos_of_pos hx a]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hx k h1, Real.rpow_pos_of_pos hx c]
open Real in
theorem tI_nonneg (β ν : ℝ) (M : ℕ) (s : Fin (n + 1) → ℝ) (t : Fin n → ℝ) : 0 ≤ tI β ν M s t :=
  Finset.prod_nonneg fun _ _ => by positivity
open Real in
theorem tI_antitone (β ν : ℝ) {M₁ M : ℕ} (h : M₁ ≤ M) (s : Fin (n + 1) → ℝ) (t : Fin n → ℝ) : tI β ν M s t ≤ tI β ν M₁ s t := by
  have p : ∀ x : ℝ, ((1 + exp x) ^ M)⁻¹ ≤ ((1 + exp x) ^ M₁)⁻¹ := fun x =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [exp_pos x]) h)
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul (p _) (p _) (by positivity) (by positivity)) (exp_pos _).le
open Real in
theorem tI_eq_exp_mul_tI_zero (β ν : ℝ) (M : ℕ) (s : Fin (n + 1) → ℝ) (t : Fin n → ℝ) : tI β ν M s t = exp (-ν * ∑ i, t i) * tI β 0 M s t := by
  have : exp (-ν * ∑ i, t i) = ∏ i, exp (-(ν * t i)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]; congr 1; ring
  rw [this]
  unfold GaugeTorusIntegral.tI
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show exp (β * |t i| - ν * t i) = exp (-(ν * t i)) * exp (β * |t i| - 0 * t i) by rw [← Real.exp_add]; congr 1; ring]
  ring
open Real in
theorem tI_le_exp_mul_add {ν A : ℝ} (h : |ν| ≤ A) (β : ℝ) (M : ℕ) (s : Fin (n + 1) → ℝ) (t : Fin n → ℝ) :
    tI β ν M s t ≤ exp (-ν * ∑ j, s j) * (exp (A * ∑ j, s j) * tI β A M s t + exp (-A * ∑ j, s j) * tI β (-A) M s t) := by
  rw [tI_eq_exp_mul_tI_zero β ν, tI_eq_exp_mul_tI_zero β A, tI_eq_exp_mul_tI_zero β (-A)]
  have P := tI_nonneg β 0 M s t
  set T := ∑ i, t i
  set S := ∑ j, s j
  have e := exp_split (ν := -ν) (A := A) (by rwa [abs_neg]) (T - S)
  have e2 : exp (-ν * T) = exp (-ν * S) * exp (-ν * (T - S)) := by rw [← Real.exp_add]; congr 1; ring
  have e3 : exp (A * S) * exp (-A * T) = exp (-A * (T - S)) := by rw [← Real.exp_add]; congr 1; ring
  have e4 : exp (-A * S) * exp (- -A * T) = exp (A * (T - S)) := by rw [← Real.exp_add]; congr 1; ring
  calc _ = exp (-ν * S) * exp (-ν * (T - S)) * tI β 0 M s t := by rw [e2]
    _ ≤ exp (-ν * S) * (exp (A * (T - S)) + exp (-A * (T - S))) * tI β 0 M s t := by gcongr
    _ = _ := by rw [← e3, ← e4]; ring
open Real in
theorem prod_sh (B c : ℝ) (s : Fin (n + 1) → ℝ) : ∏ j, exp (B * |s j| - c * s j) = exp (-c * ∑ j, s j) * ∏ j, exp (B * |s j|) := by
  have : exp (-c * ∑ j, s j) = ∏ j, exp (-(c * s j)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]; congr 1; ring
  rw [this, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [← Real.exp_add]; congr 1; ring
open Real in
theorem torus_integral_uniform_bound (n : ℕ) (β A ε : ℝ) (N : ℕ) (hA : 0 ≤ A) (hβ : A ≤ β) (hε : 0 < ε) : ∃ (M : ℕ) (C : ℝ), ∀ ν, |ν| ≤ A → ∀ s : Fin (n + 1) → ℝ,
    Integrable (tI β ν M s) ∧ ∫ t, tI β ν M s t ≤ C * ((∏ j, exp ((β + ε) * |s j| - ν * s j)) *
      ∏ p : NP (n + 1), ((1 + exp (s p.1.1 - s p.1.2)) ^ N)⁻¹) := by
  obtain ⟨M₁, C₁, h1⟩ := ArchimedeanWhittakerTheory.GodementGaugeCalculus.gauge_torus_integral n β A ε N (by rwa [abs_of_nonneg hA]) hε
  obtain ⟨M₂, C₂, h2⟩ := ArchimedeanWhittakerTheory.GodementGaugeCalculus.gauge_torus_integral n β (-A) ε N (by rwa [abs_neg, abs_of_nonneg hA]) hε
  set M := max M₁ M₂
  have ms : ∀ ν s, AEStronglyMeasurable (tI β ν M s : (Fin n → ℝ) → ℝ) volume := fun ν s => by
    refine Measurable.aestronglyMeasurable ?_
    unfold GaugeTorusIntegral.tI; fun_prop
  have up : ∀ ν {M' : ℕ} s, M' ≤ M → Integrable (tI β ν M' s) → Integrable (tI β ν M s) ∧ ∫ t, tI β ν M s t ≤ ∫ t, tI β ν M' s t := fun ν M' s hM i => by
    have i' : Integrable (tI β ν M s) := i.mono' (ms ν s) (.of_forall fun t => by
      rw [Real.norm_of_nonneg (tI_nonneg _ _ _ _ _)]; exact tI_antitone _ _ hM _ _)
    exact ⟨i', integral_mono i' i fun t => tI_antitone _ _ hM _ _⟩
  refine ⟨M, C₁ + C₂, fun ν hν s => ?_⟩
  obtain ⟨i₁, j₁⟩ := up A s (le_max_left _ _) (h1 s).1
  obtain ⟨i₂, j₂⟩ := up (-A) s (le_max_right _ _) (h2 s).1
  have k₁ := j₁.trans (h1 s).2
  have k₂ := j₂.trans (h2 s).2
  set S := ∑ j, s j with hS
  have i₃ : Integrable fun t => exp (-ν * S) * (exp (A * S) * tI β A M s t + exp (-A * S) * tI β (-A) M s t) :=
    ((i₁.const_mul _).add (i₂.const_mul _)).const_mul _
  refine ⟨i₃.mono' (ms ν s) (.of_forall fun t => ?_), (integral_mono ?_ i₃ fun t => tI_le_exp_mul_add hν β M s t).trans ?_⟩
  · rw [Real.norm_of_nonneg (tI_nonneg _ _ _ _ _)]; exact tI_le_exp_mul_add hν β M s t
  · exact i₃.mono' (ms ν s) (.of_forall fun t => by
      rw [Real.norm_of_nonneg (tI_nonneg _ _ _ _ _)]; exact tI_le_exp_mul_add hν β M s t)
  rw [integral_const_mul, integral_add (i₁.const_mul _) (i₂.const_mul _), integral_const_mul, integral_const_mul, prod_sh]
  rw [prod_sh] at k₁ k₂
  set E := ∏ j, exp ((β + ε) * |s j|)
  set Q := ∏ p : NP (n + 1), ((1 + exp (s p.1.1 - s p.1.2)) ^ N)⁻¹
  have l₁ := mul_le_mul_of_nonneg_left k₁ (exp_pos (A * S)).le
  have l₂ := mul_le_mul_of_nonneg_left k₂ (exp_pos (-A * S)).le
  have e₁ : exp (A * S) * (C₁ * (exp (-A * S) * E * Q)) = C₁ * (E * Q) := by
    have : exp (A * S) * exp (-A * S) = 1 := by rw [← Real.exp_add]; simp
    linear_combination C₁ * E * Q * this
  have e₂ : exp (-A * S) * (C₂ * (exp (- -A * S) * E * Q)) = C₂ * (E * Q) := by
    have : exp (-A * S) * exp (- -A * S) = 1 := by rw [← Real.exp_add]; simp
    linear_combination C₂ * E * Q * this
  rw [e₁] at l₁
  rw [e₂] at l₂
  calc _ ≤ exp (-ν * S) * (C₁ * (E * Q) + C₂ * (E * Q)) := mul_le_mul_of_nonneg_left (add_le_add l₁ l₂) (exp_pos _).le
    _ = _ := by ring
end CyclicBaseChange.I.GodementUniformBounds
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GodementUniformBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (UniT)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
open Real in
theorem godementWhittaker_uniform_gauge_bound (hI : IwasawaMeasureFormula) (b : Bool) {A α ε : ℝ} (hA : 0 ≤ A) (hAα : A ≤ α) (hε : 0 < ε) (N : ℕ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (C₂ : ℝ) :
    ∃ Cc : ℝ, ∀ (χ : 𝕜 → ℂ) (ν : ℝ) (W : G 𝕜 n → ℂ) (α₀ : ℝ), IsQuasiCharacterOfExponent χ ν → |ν| ≤ A → WhittakerWithSharpGauge b α₀ W →
      (∀ g, ‖W g‖ ≤ C₂ * gg (α + ε / 2) 0 g) → ∀ g, ‖God b χ W Φ g‖ ≤ Cc * gg (α + ε) N g := by
  have d0 : (0 : ℝ) < dk 𝕜 := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := 𝕜))
  obtain ⟨c, -, hc⟩ := godement_integral_unfolding hI 𝕜 n
  obtain ⟨M, C₃, h3'⟩ := torus_integral_uniform_bound n (dk 𝕜 * (α + ε / 2)) (dk 𝕜 * A) (dk 𝕜 * (ε / 2)) N (by positivity)
    (by gcongr; linarith) (by positivity)
  obtain ⟨C₁, h1⟩ := ArchimedeanWhittakerTheory.GodementGaugeCalculus.kBd 𝕜 n b Φ M
  refine ⟨c * (|C₁| * |C₂| * C₃), fun χ ν W α₀ hχ hν hW h2 g => ?_⟩
  have h3 := h3' (dk 𝕜 * ν) (by rw [abs_mul, abs_of_pos d0]; gcongr)
  have ne := ArchimedeanWhittakerTheory.GodementGaugeCalculus.godementUnipotentEquivariance_of_Iw hI 𝕜 n b χ W Φ hW.ne
  obtain ⟨u, hu, s, k', hk', rfl⟩ := exists_iwasawa_decomposition_dg g
  rw [ne u hu, norm_mul, ps_norm, one_mul, SchwartzFiniteDifferences.gauge_unipotent_mul _ _ hu, (hc b χ ν α₀ W Φ _ hχ hW).2]
  set A' := |C₁| * |C₂| * exp (∑ j : Fin (n + 1), -(dk 𝕜 * (j * s j))) with hA'
  have t0 : ∀ t, 0 ≤ tI (dk 𝕜 * (α + ε / 2)) (dk 𝕜 * ν) M s t := fun t => Finset.prod_nonneg fun _ _ => by positivity
  have key := nu_bd (H := fun t => A' * tI (dk 𝕜 * (α + ε / 2)) (dk 𝕜 * ν) M s t) ((h3 s).1.const_mul A')
    (by unfold GaugeTorusIntegral.tI; fun_prop) (fun t => mul_nonneg (by positivity) (t0 t))
    (f := fun t => K b Φ t (dg s * k') * W t * (χ (dt t⁻¹) * ab (dt t⁻¹) ((n + 1) / 2))) fun t k hk => by
      have e : ‖χ (dt (dg t * k)⁻¹) * ab (dt (dg t * k)⁻¹) ((n + 1) / 2)‖ = exp (∑ a, -(dk 𝕜 * (ν + (n + 1) / 2)) * t a) := by
        rw [norm_mul, hχ.nm _ (SchwartzFiniteDifferences.glDet_ne_zero₃ _), ab_norm (SchwartzFiniteDifferences.glDet_ne_zero₃ _), ← rpow_add (norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ _)), glDet_inv₂, norm_inv,
          inv_rpow (norm_nonneg _), ← rpow_neg (norm_nonneg _), norm_det_expDiagonal_mul_rpow_eq_exp_sum t hk]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by simp; ring
      have a1 := (h1 t s k hk k' hk').trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      have a2 := (h2 (dg t * k)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _))
      rw [gauge_dg _ _ t hk] at a2
      rw [norm_mul, norm_mul, e]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)) (Real.exp_pos _).le).trans (le_of_eq ?_)
      simp only [pow_zero, inv_one, Finset.prod_const_one, mul_one, hA', GaugeTorusIntegral.tI]
      rw [Finset.prod_mul_distrib (f := fun i => exp _), ← Real.exp_sum]
      have z : ∀ a b c d e f P Q R : ℝ, a + b + c = d + e + f →
          P * (exp a * R) * (Q * exp b) * exp c = P * Q * exp d * (exp e * R) * exp f := fun a b c d e f P Q R h => by
        have := congrArg exp h
        simp only [Real.exp_add] at this
        linear_combination P * Q * R * this
      refine z _ _ _ _ _ _ _ _ _ ?_
      rw [mul_sub, Finset.sum_neg_distrib, sub_eq_neg_add, add_assoc, add_assoc, add_assoc]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by simp [rhoB]; ring
  rw [integral_const_mul] at key
  have key2 := key.trans (mul_le_mul_of_nonneg_left (h3 s).2 (by positivity))
  have e : ‖χ (dt (dg s * k')) * ab (dt (dg s * k')) (n / 2)‖ = exp (∑ a, (dk 𝕜 * (ν + n / 2)) * s a) := by
    rw [norm_mul, hχ.nm _ (SchwartzFiniteDifferences.glDet_ne_zero₃ _), ab_norm (SchwartzFiniteDifferences.glDet_ne_zero₃ _), ← rpow_add (norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ _)), norm_det_expDiagonal_mul_rpow_eq_exp_sum s hk']
    congr 1
    exact Finset.sum_congr rfl fun a _ => by simp; left; ring
  rw [norm_mul, e, norm_mul, Complex.norm_real, NNReal.norm_eq, gauge_dg _ _ s hk']
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key2 c.2) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [hA', ← Real.exp_sum]
  have z : ∀ a b c d P Q S R : ℝ, a + b + c = d →
      exp a * (P * (Q * exp b * (S * (exp c * R)))) = P * (Q * S) * (exp d * R) := fun a b c d P Q S R h => by
    have := congrArg exp h
    simp only [Real.exp_add] at this
    linear_combination P * Q * S * R * this
  refine z _ _ _ _ _ _ _ _ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by push_cast; ring
theorem exists_godement_majorant_fixed_exponent (hI : IwasawaMeasureFormula) (b : Bool) (e α : ℝ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (R : ℝ) (S : Set ℂ) (W : ℂ → G 𝕜 n → ℂ)
    (hB : ∀ q : ℕ, ∃ C : ℝ, ∀ τ ∈ S, ∀ g, ‖W τ g‖ ≤ C * gg α q g) :
    ∃ D : G 𝕜 n → ℝ, Integrable D (μG 𝕜 n) ∧ ∀ g, ContinuousMatrixHeight g ≤ R → ∀ τ ∈ S, ∀ h,
      ‖GodementInnerIntegral b Φ h g‖ * ‖W τ h⁻¹‖ * ‖dt h‖ ^ (dk 𝕜 * (e + ((n : ℝ) - 1) / 2)) ≤ D h := by
  obtain ⟨-, -, ⟨c, c0, c1, h3⟩, -⟩ := hI 𝕜 n
  set M := Module.finrank ℝ (Fin n → Fin n → 𝕜) + 1
  obtain ⟨q, hq⟩ := exists_gg_inv_mul_norm_dt_pow_le 𝕜 n α (dk 𝕜 * (e + ((n : ℝ) - 1) / 2 - n))
  obtain ⟨C, hC⟩ := hB q
  obtain ⟨C', C0, hC'⟩ := exists_norm_Fy_le_inv_pow b Φ R (q + M)
  refine ⟨fun h => (C' * |C| * (n + 1) ^ q) * (((1 + nm h) ^ M)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * n)), Integrable.const_mul ?_ _, fun g hg τ hτ h => ?_⟩
  · have : (volume : Measure (Fin n → 𝕜)).IsAddHaarMeasure := inferInstance
    have : (volume : Measure (Fin n → Fin n → 𝕜)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    have ij := integrable_inv_one_add_norm_pow_finrank_succ (volume : Measure (Fin n → Fin n → 𝕜))
    have cf : Continuous fun h : G 𝕜 n => ((1 + nm h) ^ M)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * n) :=
      (((continuous_const.add continuous_matrixSize₂).pow _).inv₀ fun h => by
        have := matrixSize_nonneg h
        show (1 + nm h) ^ M ≠ 0
        positivity).mul (continuous_glDet₂.norm.pow _)
    refine ⟨cf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun h => by have := matrixSize_nonneg h; positivity)).2 ?_⟩
    have := h3 (fun x => ENNReal.ofReal ((1 + ‖x‖) ^ M)⁻¹) (by fun_prop)
    refine lt_of_eq_of_lt (Eq.trans (lintegral_congr fun h => ?_) this) (ENNReal.mul_lt_top c1.lt_top ij.lintegral_lt_top)
    rw [ENNReal.ofReal_mul (by have := matrixSize_nonneg h; positivity)]; rfl
  · have d0 := norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ h)
    have X := matrixSize_nonneg h
    have Z := norm_nonneg (lr h⁻¹)
    have ee : ‖dt h‖ ^ (dk 𝕜 * (e + ((n : ℝ) - 1) / 2)) = ‖dt h‖ ^ (dk 𝕜 * (e + ((n : ℝ) - 1) / 2 - n)) * ‖dt h‖ ^ (dk 𝕜 * n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add d0]
      congr 1; push_cast; ring
    have g0 := SchwartzFiniteDifferences.gauge_nonneg_gl₃ α q h⁻¹
    have w : ‖W τ h⁻¹‖ ≤ |C| * gg α q h⁻¹ := (hC τ hτ _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) g0)
    have z : ((1 + ‖lr h⁻¹‖) ^ M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    rw [ee]
    calc _ ≤ C' * (((1 + nm h) ^ (q + M))⁻¹ * ((1 + ‖lr h⁻¹‖) ^ (q + M))⁻¹) * (|C| * gg α q h⁻¹) *
          (‖dt h‖ ^ (dk 𝕜 * (e + ((n : ℝ) - 1) / 2 - n)) * ‖dt h‖ ^ (dk 𝕜 * n)) := by gcongr; exact hC' h g hg
      _ = C' * (((1 + nm h) ^ (q + M))⁻¹ * ((1 + ‖lr h⁻¹‖) ^ (q + M))⁻¹) * |C| * ‖dt h‖ ^ (dk 𝕜 * n) *
          (gg α q h⁻¹ * ‖dt h‖ ^ (dk 𝕜 * (e + ((n : ℝ) - 1) / 2 - n))) := by ring
      _ ≤ C' * (((1 + nm h) ^ (q + M))⁻¹ * ((1 + ‖lr h⁻¹‖) ^ (q + M))⁻¹) * |C| * ‖dt h‖ ^ (dk 𝕜 * n) *
          ((n + 1) ^ q * (1 + nm h) ^ q * (1 + ‖lr h⁻¹‖) ^ q) := mul_le_mul_of_nonneg_left (hq h) (by positivity)
      _ = (C' * |C| * (n + 1) ^ q) * (((1 + nm h) ^ M)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * n)) * ((1 + ‖lr h⁻¹‖) ^ M)⁻¹ := by
          rw [pow_add (1 + nm h), pow_add (1 + ‖lr h⁻¹‖)]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) z
theorem exists_godement_majorant_uniform (hI : IwasawaMeasureFormula) (b : Bool) {A α : ℝ} (hA : 0 ≤ A) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (R : ℝ) (S : Set ℂ) (W : ℂ → G 𝕜 n → ℂ)
    (hB : ∀ q : ℕ, ∃ C : ℝ, ∀ τ ∈ S, ∀ g, ‖W τ g‖ ≤ C * gg α q g) :
    ∃ D : G 𝕜 n → ℝ, Integrable D (μG 𝕜 n) ∧ ∀ g, ContinuousMatrixHeight g ≤ R → ∀ τ ∈ S, ∀ (χ : 𝕜 → ℂ) (ν : ℝ), IsQuasiCharacterOfExponent χ ν → |ν| ≤ A →
      ∀ h, ‖I b χ (W τ) Φ g h‖ ≤ D h := by
  obtain ⟨D₁, i₁, h₁⟩ := exists_godement_majorant_fixed_exponent hI b (-A) α Φ R S W hB
  obtain ⟨D₂, i₂, h₂⟩ := exists_godement_majorant_fixed_exponent hI b A α Φ R S W hB
  refine ⟨fun h => D₁ h + D₂ h, i₁.add i₂, fun g hg τ hτ χ ν hχ hν h => ?_⟩
  have d0 := norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ h)
  have dd : (0 : ℝ) ≤ dk 𝕜 := by positivity
  obtain ⟨l₁, l₂⟩ := abs_le.1 hν
  have e : ‖χ (dt h) * ab (dt h) (((n : ℂ) - 1) / 2)‖ = ‖dt h‖ ^ (dk 𝕜 * (ν + ((n : ℝ) - 1) / 2)) := by
    rw [norm_mul, hχ.nm _ (SchwartzFiniteDifferences.glDet_ne_zero₃ h), ab_norm (SchwartzFiniteDifferences.glDet_ne_zero₃ h), ← Real.rpow_add d0]
    congr 1; simp; ring
  have s := rpow_le_rpow_add_rpow (a := dk 𝕜 * (-A + ((n : ℝ) - 1) / 2)) (b := dk 𝕜 * (ν + ((n : ℝ) - 1) / 2))
    (c := dk 𝕜 * (A + ((n : ℝ) - 1) / 2)) d0 (by gcongr) (by gcongr)
  rw [I, norm_mul, norm_mul, e]
  calc _ ≤ ‖GodementInnerIntegral b Φ h g‖ * ‖W τ h⁻¹‖ * (‖dt h‖ ^ (dk 𝕜 * (-A + ((n : ℝ) - 1) / 2)) + ‖dt h‖ ^ (dk 𝕜 * (A + ((n : ℝ) - 1) / 2))) := by gcongr
    _ ≤ _ := by rw [mul_add]; exact add_le_add (h₁ g hg τ hτ h) (h₂ g hg τ hτ h)
end CyclicBaseChange.I.GodementUniformBounds
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.MirabolicUnfoldingIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem continuous_expDiagonal₂ : Continuous (dg : (Fin n → ℝ) → G 𝕜 n) := by
  have i : ∀ t : Fin n → ℝ, (dg (𝕜 := 𝕜) t)⁻¹ = dg (-t) := fun t => inv_eq_of_mul_eq_one_right (Units.ext (by
    simp only [Units.val_mul, GaugeIntegrability₃.expDiagonal_val, diagonal_mul_diagonal, ← RCLike.ofReal_mul, ← Real.exp_add]; simp))
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp only [Function.comp_def, GaugeIntegrability₃.expDiagonal_val]; exact Continuous.matrix_diagonal (by fun_prop)
  · simp only [i, GaugeIntegrability₃.expDiagonal_val]; exact Continuous.matrix_diagonal (by fun_prop)
def rw' (𝕜 : Type) [RCLike 𝕜] (t : Fin n → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i)))
theorem rw_m : Measurable (rw' 𝕜 : (Fin n → ℝ) → _) := ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
theorem nu_l {f : G 𝕜 n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂νS 𝕜 n = ∫⁻ t, rw' 𝕜 t * ∫⁻ k : MaximalCompactGL 𝕜 n, f (dg t * k.1) ∂hm _ := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have c : Measurable fun p : (Fin n → ℝ) × MaximalCompactGL 𝕜 n => dg p.1 * p.2.1 :=
    ((continuous_expDiagonal₂.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  rw [νS, lintegral_map hf c, lintegral_prod (fun p : (Fin n → ℝ) × MaximalCompactGL 𝕜 n => f (dg p.1 * p.2.1)) (hf.comp c).aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul _ rw_m (hf.comp c).lintegral_prod_right'
def aR (r : ℝ) : G 𝕜 (n + 1) := dg (Fin.snoc 0 r)
theorem continuous_aR : Continuous (aR : ℝ → G 𝕜 (n + 1)) := continuous_expDiagonal₂.comp (continuous_pi fun i => by
  induction i using Fin.lastCases <;> simp <;> fun_prop)
theorem val_aR (r : ℝ) : (aR (𝕜 := 𝕜) (n := n) r).val = diagonal (Fin.snoc (fun _ => 1) ((Real.exp r : ℝ) : 𝕜)) := by
  rw [aR, GaugeIntegrability₃.expDiagonal_val]; congr 1; funext i; induction i using Fin.lastCases <;> simp
theorem dg_snoc_eq (s : Fin n → ℝ) (r : ℝ) : dg (𝕜 := 𝕜) (Fin.snoc s r) = GodementSections.em (dg s) * aR r := Units.ext (by
  rw [Units.val_mul, val_aR, GaugeIntegrability₃.expDiagonal_val]
  apply Jac.matrix_ext_castSucc_last <;> intros <;>
    simp [GodementSections.em, Jac.blockEmbedding_castSucc_castSucc, Jac.blockEmbedding_castSucc_last, Jac.blockEmbedding_last_castSucc, Jac.blockEmbedding_last_last, GaugeIntegrability₃.expDiagonal_val, diagonal_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm])
theorem em_mul_aR_comm (h : G 𝕜 n) (r : ℝ) : GodementSections.em h * aR r = aR r * GodementSections.em h := Units.ext (by
  rw [Units.val_mul, Units.val_mul, val_aR]
  apply Jac.matrix_ext_castSucc_last <;> intros <;> simp [GodementSections.em, Jac.blockEmbedding_castSucc_castSucc, Jac.blockEmbedding_castSucc_last, Jac.blockEmbedding_last_castSucc, Jac.blockEmbedding_last_last])
theorem em_K {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : GodementSections.em k ∈ MaximalCompactGL 𝕜 (n + 1) := by
  rw [GaugeIntegrability₃.em_eq]; exact (L.emb_K (l := 1) hk).1
theorem lr_eq (g : G 𝕜 (n + 1)) : lr g = g.val (Fin.last n) := funext fun c => GaugeIntegrability₃.lr_ap g _ (by simp) c
theorem lr_em (h : G 𝕜 n) (g : G 𝕜 (n + 1)) : lr (GodementSections.em h * g) = lr g := by
  funext c; simp [lr_eq, mul_apply, Fin.sum_univ_castSucc, GodementSections.em, Jac.blockEmbedding_last_castSucc, Jac.blockEmbedding_last_last]
theorem lastRow_expDiagonal_mul (t : Fin (n + 1) → ℝ) (g : G 𝕜 (n + 1)) : lr (dg t * g) = Real.exp (t (Fin.last n)) • lr g := by
  funext c; simp [lr_eq, GaugeIntegrability₃.expDiagonal_val, RCLike.real_smul_eq_coe_mul]
def wt (r : ℝ) (h : G 𝕜 n) : ℝ≥0 := Real.nnabs (Real.exp (dk 𝕜 * n * r)) * SchwartzFiniteDifferences₂.jc h
theorem continuous_jc : Continuous (SchwartzFiniteDifferences₂.jc : G 𝕜 n → ℝ≥0) :=
  (EuclideanFourierIntegrals.continuous_glDet.nnnorm.pow _).inv₀ fun h => pow_ne_zero _ (nnnorm_ne_zero_iff.2 (EuclideanFourierIntegrals.glDet_ne_zero h))
theorem wt_c : Continuous fun p : ℝ × G 𝕜 n => wt p.1 p.2 :=
  (show Continuous fun p : ℝ × G 𝕜 n => Real.nnabs (Real.exp (dk 𝕜 * n * p.1)) from Continuous.subtype_mk (by fun_prop) _).mul (continuous_jc.comp continuous_snd)
theorem wt_eq (s : Fin n → ℝ) (r : ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) :
    rw' 𝕜 s * wt r (dg s * k) = rw' 𝕜 (Fin.snoc s r : Fin (n + 1) → ℝ) := by
  have : (wt r (dg s * k) : ℝ) = Real.exp (dk 𝕜 * n * r - dk 𝕜 * ∑ i, s i) := by
    rw [Real.exp_sub, mul_comm _ (∑ i, s i), Real.exp_mul _ (dk 𝕜 : ℝ), Real.exp_sum, ← GaugeIntegrability₃.norm_dt_dg_mul_eq_prod_exp s hk, Real.rpow_natCast]
    simp [wt, SchwartzFiniteDifferences₂.jc, div_eq_mul_inv]
  rw [← ENNReal.ofReal_coe_nnreal, this, rw', rw', ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, GaugeIntegrability₃.rho_succ, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [rhoB]; ring
theorem nu_succ (hI : IwasawaMeasureFormula) {f : G 𝕜 (n + 1) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ g, f g ∂νS 𝕜 (n + 1) =
    ∫⁻ p : (ℝ × MaximalCompactGL 𝕜 (n + 1)) × G 𝕜 n, wt p.1.1 p.2 * f (GodementSections.em p.2 * (aR p.1.1 * p.1.2.1)) ∂((volume.prod (hm _)).prod (νS 𝕜 n)) := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 (n + 1))
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 (n + 1))
  have := (hI 𝕜 n).1
  have e := @GaugeIntegrability₃.em_cont 𝕜 _ n
  have a := @continuous_aR 𝕜 _ n
  have d := @continuous_expDiagonal₂ 𝕜 _ n
  have d' := @continuous_expDiagonal₂ 𝕜 _ (n + 1)
  have m : Measurable fun p : (ℝ × MaximalCompactGL 𝕜 (n + 1)) × G 𝕜 n => wt p.1.1 p.2 * f (GodementSections.em p.2 * (aR p.1.1 * p.1.2.1)) :=
    (wt_c.comp (f := fun p : (ℝ × MaximalCompactGL 𝕜 (n + 1)) × G 𝕜 n => (p.1.1, p.2)) (by fun_prop)).measurable.coe_nnreal_ennreal.mul
      (hf.comp (Continuous.measurable (by fun_prop)))
  have m0 : Measurable fun t : Fin (n + 1) → ℝ => rw' 𝕜 t * ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), f (dg t * k.1) ∂hm _ :=
    rw_m.mul (Measurable.lintegral_prod_right' (f := fun p : (Fin (n + 1) → ℝ) × MaximalCompactGL 𝕜 (n + 1) => f (dg p.1 * p.2.1))
      (hf.comp (Continuous.measurable (by fun_prop))))
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) (Fin.last n)).symm
  rw [nu_l hf, lintegral_prod _ m.aemeasurable, lintegral_prod _ m.lintegral_prod_right'.aemeasurable]
  refine (mp.lintegral_comp m0).symm.trans ?_
  refine (lintegral_prod _ (m0.comp mp.measurable).aemeasurable).trans (lintegral_congr fun r => ?_)
  have m1 : Measurable (Function.uncurry fun (k : MaximalCompactGL 𝕜 (n + 1)) (h : G 𝕜 n) => wt r h * f (GodementSections.em h * (aR r * k.1))) :=
    m.comp (f := fun p : MaximalCompactGL 𝕜 (n + 1) × G 𝕜 n => ((r, p.1), p.2)) (by fun_prop)
  dsimp only
  rw [lintegral_lintegral_swap m1.aemeasurable, nu_l m1.lintegral_prod_left]
  refine lintegral_congr fun s => ?_
  have : ∀ κ : MaximalCompactGL 𝕜 n, rw' 𝕜 s * ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), wt r (dg s * κ.1) * f (GodementSections.em (dg s * κ.1) * (aR r * k.1)) ∂hm _ =
      rw' 𝕜 (Fin.snoc s r : Fin (n + 1) → ℝ) * ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), f (dg (Fin.snoc s r) * k.1) ∂hm _ := fun κ => by
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← mul_assoc, wt_eq s r κ.2,
      ← lintegral_mul_left_eq_self (fun k : MaximalCompactGL 𝕜 (n + 1) => f (dg (Fin.snoc s r) * k.1)) ⟨_, em_K κ.2⟩]
    simp only [dg_snoc_eq, SchwartzFiniteDifferences₂.em_mul, Subgroup.coe_mul, mul_assoc, ← mul_assoc (GodementSections.em κ.1), em_mul_aR_comm κ.1]
  rw [← lintegral_const_mul' (rw' 𝕜 s) _ ENNReal.ofReal_ne_top]
  simp only [this]
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_last']
theorem lr_mul (a b : G 𝕜 n) : lr (a * b) = lr a ᵥ* b.val := by simp [lr]
theorem lr_K {k : G 𝕜 (n + 1)} (hk : k ∈ MaximalCompactGL 𝕜 (n + 1)) : ‖EuclideanFourierIntegrals.toE (lr k)‖ = 1 := by
  have := congrFun₂ (B.K_mul hk) (Fin.last n) (Fin.last n)
  simp only [mul_apply, conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, one_apply_eq] at this
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, one_pow, lr_eq]
  show ∑ i, ‖k.val (Fin.last n) i‖ ^ 2 = 1
  exact_mod_cast this
theorem orb {ξ : Fin (n + 1) → 𝕜} (h : ξ (Fin.last n) ≠ 0) : ∃ k ∈ MaximalCompactGL 𝕜 (n + 1), ξ = ‖EuclideanFourierIntegrals.toE ξ‖ • lr k := by
  have d : (updateRow (1 : Matrix _ _ 𝕜) (Fin.last n) ξ).det ≠ 0 := by rw [← cramer_transpose_apply]; simpa using h
  obtain ⟨u, hu, s, k, hk, e⟩ := GaugeTorusIntegral.exists_iwasawa_decomposition_dg (GeneralLinearGroup.mkOfDetNeZero _ d)
  have := congrArg lr e
  rw [EuclideanFourierIntegrals.lr_uni hu, lastRow_expDiagonal_mul, lr_eq] at this
  replace this : ξ = Real.exp (s (Fin.last n)) • lr k := by simpa using this
  refine ⟨k, hk, ?_⟩
  conv_rhs => rw [this, map_smul, norm_smul, lr_K hk, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact this
theorem vecMul_eq_transposeInv_inv_mulVec (ξ : Fin n → 𝕜) (x : G 𝕜 n) : ξ ᵥ* x.val = (tr x⁻¹).val *ᵥ ξ := (mulVec_transpose _ _).symm
theorem polar : ∃ c : ℂ, c ≠ 0 ∧ ∀ Θ : (Fin (n + 1) → 𝕜) → ℂ, Continuous Θ → Integrable Θ →
    ∫ r : ℝ, ∫ k : MaximalCompactGL 𝕜 (n + 1), (Real.exp (dk 𝕜 * (n + 1) * r) : ℂ) * Θ (Real.exp r • lr k.1) ∂hm _ = c * ∫ ξ, Θ ξ := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 (n + 1))
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 (n + 1))
  have d0 := SchwartzFourierTransform.realDegree_pos₁₀ (𝕜 := 𝕜)
  have fr : Module.finrank ℝ (EuclideanFourierIntegrals.EuclideanCoordinateSpace 𝕜 (Fin (n + 1))) = dk 𝕜 * (n + 1) := by
    rw [← EuclideanFourierIntegrals.toE.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]; simp [mul_comm]
  have : Nontrivial (EuclideanFourierIntegrals.EuclideanCoordinateSpace 𝕜 (Fin (n + 1))) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [fr]; positivity)
  set a : ℝ := (volume : Measure (EuclideanFourierIntegrals.EuclideanCoordinateSpace 𝕜 (Fin (n + 1)))).real (Metric.ball 0 1)
  have a0 : a ≠ 0 := (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne).ne'
  have c0 : ((dk 𝕜 * (n + 1) : ℕ) : ℂ) * a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (by positivity)) (by exact_mod_cast a0)
  refine ⟨_, inv_ne_zero c0, fun Θ hc hi => ((eq_inv_mul_iff_mul_eq₀ c0).2 ?_)⟩
  set R : ℝ → ℂ := fun ρ => ∫ k : MaximalCompactGL 𝕜 (n + 1), Θ (ρ • lr k.1) ∂hm _
  have dK : ∀ k : MaximalCompactGL 𝕜 (n + 1), ‖dt (tr k.1⁻¹)‖ = 1 := fun k => Jac.K_det (SchwartzFiniteDifferences.tr_K (inv_mem k.2))
  have cc : Continuous fun p : (Fin (n + 1) → 𝕜) × MaximalCompactGL 𝕜 (n + 1) => Θ (p.1 ᵥ* p.2.1.val) :=
    hc.comp (continuous_fst.matrix_vecMul (by fun_prop))
  have ii : Integrable (Function.uncurry fun (ξ : Fin (n + 1) → 𝕜) (k : MaximalCompactGL 𝕜 (n + 1)) => Θ (ξ ᵥ* k.1.val)) (volume.prod (hm _)) := by
    refine ⟨cc.aestronglyMeasurable, ?_⟩
    refine lt_of_eq_of_lt (lintegral_prod_symm' _ cc.measurable.enorm) ?_
    have : ∀ k : MaximalCompactGL 𝕜 (n + 1), ∫⁻ ξ, ‖Θ (ξ ᵥ* k.1.val)‖ₑ = ∫⁻ ξ, ‖Θ ξ‖ₑ := fun k => by
      have j : SchwartzFiniteDifferences₂.jc (tr k.1⁻¹) = 1 := by rw [SchwartzFiniteDifferences₂.jc, show ‖dt (tr k.1⁻¹)‖₊ = 1 from NNReal.eq (dK k)]; simp
      simp only [vecMul_eq_transposeInv_inv_mulVec]; rw [SchwartzFiniteDifferences₂.lint_mv _ hc.measurable.enorm, j]; simp
    refine lt_of_eq_of_lt (lintegral_congr this) ?_
    rw [lintegral_const, measure_univ, mul_one]; exact hi.2
  have e1 : ∫ ξ, Θ ξ = ∫ ξ : Fin (n + 1) → 𝕜, R ‖EuclideanFourierIntegrals.toE ξ‖ := by
    calc _ = ∫ k : MaximalCompactGL 𝕜 (n + 1), (∫ ξ, Θ (ξ ᵥ* k.1.val)) ∂hm _ := by
          have : ∀ k : MaximalCompactGL 𝕜 (n + 1), ∫ ξ, Θ (ξ ᵥ* k.1.val) = ∫ ξ, Θ ξ := fun k => by
            simp only [vecMul_eq_transposeInv_inv_mulVec]; rw [GaugeTorusIntegral.int_mv (tr k.1⁻¹) hc]; simp [ab, dK]
          simp [this]
      _ = _ := by
          rw [← integral_integral_swap ii]
          refine integral_congr_ae ((Measure.ae_eval_ne (fun _ => (volume : Measure 𝕜)) (Fin.last n) 0).mono fun ξ h => ?_)
          obtain ⟨k, hk, e⟩ := orb h
          simp only [R]
          rw [← integral_mul_left_eq_self (fun κ : MaximalCompactGL 𝕜 (n + 1) => Θ (‖EuclideanFourierIntegrals.toE ξ‖ • lr κ.1)) ⟨k, hk⟩]
          simp only [Subgroup.coe_mul, lr_mul, ← smul_vecMul, ← e]
  rw [e1, EuclideanFourierIntegrals.measurePreserving_toEuclidean.integral_comp EuclideanFourierIntegrals.toE.toHomeomorph.measurableEmbedding (fun x => R ‖x‖), integral_fun_norm_addHaar, fr,
    ← Real.range_exp, ← image_univ, integral_image_eq_integral_abs_deriv_smul .univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn, Measure.restrict_univ, nsmul_eq_mul,
    Complex.real_smul, mul_assoc]
  congr 3; funext r
  rw [integral_const_mul, smul_smul, abs_of_pos (Real.exp_pos _), ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity)),
    Complex.real_smul, ← Real.exp_nat_mul]
  push_cast; rfl
theorem pb (hI : IwasawaMeasureFormula) : ∃ c : ℂ, c ≠ 0 ∧ ∀ (F : G 𝕜 (n + 1) → ℂ) (Θ : (Fin (n + 1) → 𝕜) → ℂ) (β : ℂ), Continuous F → Continuous Θ →
    Integrable Θ → Integrable (fun m => F m * Θ (lr m) * ab (dt m) 1) (νS 𝕜 (n + 1)) → (∀ g, ∫ h, F (GodementSections.em h * g) ∂νS 𝕜 n = β) →
    ∫ m, F m * Θ (lr m) * ab (dt m) 1 ∂νS 𝕜 (n + 1) = c * β * ∫ ξ, Θ ξ := by
  obtain ⟨c, c0, h⟩ := polar (𝕜 := 𝕜) (n := n)
  refine ⟨c, c0, fun F Θ β cF cΘ iΘ hi hβ => ?_⟩
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 (n + 1))
  have := (hI 𝕜 n).1
  have e := @GaugeIntegrability₃.em_cont 𝕜 _ n
  have a := @continuous_aR 𝕜 _ n
  have l := @EuclideanFourierIntegrals.lr_c 𝕜 _ (n + 1)
  set H : G 𝕜 (n + 1) → ℂ := fun m => F m * Θ (lr m) * ab (dt m) 1
  have mH : Measurable H := (cF.mul (cΘ.comp l)).measurable.mul ((EuclideanFourierIntegrals.measurable_absPow 1).comp EuclideanFourierIntegrals.continuous_glDet.measurable)
  have key : ∀ (r : ℝ) (k : MaximalCompactGL 𝕜 (n + 1)) (h : G 𝕜 n), (wt r h : ℝ) * H (GodementSections.em h * (aR r * k.1)) =
      (Real.exp (dk 𝕜 * (n + 1) * r) : ℂ) * Θ (Real.exp r • lr k.1) * F (GodementSections.em h * (aR r * k.1)) := fun r k h => by
    have j : ((SchwartzFiniteDifferences₂.jc h : ℝ) : ℂ) * ‖dt h‖ ^ dk 𝕜 = 1 := by
      have := norm_ne_zero_iff.2 (EuclideanFourierIntegrals.glDet_ne_zero h); simp [SchwartzFiniteDifferences₂.jc, this]
    have q : ‖dt (aR r * k.1)‖ = Real.exp r := by rw [aR, GaugeIntegrability₃.norm_dt_dg_mul_eq_prod_exp _ k.2, Fin.prod_univ_castSucc]; simp
    have q' : lr (aR r * k.1) = Real.exp r • lr k.1 := by rw [aR, lastRow_expDiagonal_mul]; simp
    have w : (Real.exp (dk 𝕜 * (n + 1) * r) : ℂ) = Real.exp (dk 𝕜 * n * r) * Real.exp r ^ dk 𝕜 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring
    simp only [H, lr_em, q', EuclideanFourierIntegrals.determinant_map_mul (GodementSections.em h), EuclideanFourierIntegrals.glDet_blockEmbed, ab, norm_mul, q, mul_one, Complex.cpow_natCast, wt, NNReal.coe_mul,
      Real.coe_nnabs, abs_of_pos (Real.exp_pos _), w, Complex.ofReal_mul, mul_pow]
    linear_combination (Real.exp (dk 𝕜 * n * r) * Real.exp r ^ dk 𝕜 * Θ (Real.exp r • lr k.1) * F (GodementSections.em h * (aR r * k.1))) * j
  obtain ⟨i, k⟩ := A.integral_eq_of_lintegral_homogeneous (c := 1) (ν := ((volume : Measure ℝ).prod (hm (MaximalCompactGL 𝕜 (n + 1)))).prod (νS 𝕜 n)) hi
    (g := fun p => (wt p.1.1 p.2 : ℝ) * H (GodementSections.em p.2 * (aR p.1.1 * p.1.2.1)))
    (by simp only [key]; exact Continuous.measurable (by fun_prop)) one_ne_zero fun θ cθ hθ => by
      rw [nu_succ hI (f := fun m => θ (H m)) (cθ.measurable.comp mH).coe_nnreal_ennreal]
      simp only [hθ, ENNReal.coe_mul, ENNReal.coe_one, one_mul]
  have i2 := i.integral_prod_left
  rw [k, integral_prod _ i, integral_prod _ i2]
  simp only [key, integral_const_mul, hβ, integral_mul_const]
  simp only [← integral_const_mul]
  rw [h Θ cΘ iΘ]; simp only [integral_const_mul]; push_cast; ring
end CyclicBaseChange.I.MirabolicUnfoldingIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.MirabolicUnfoldingIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem whittakerGauge_blockEmbedding_le (β : ℝ) (N : ℕ) (t : G 𝕜 n) : gg β N (GodementSections.em t) ≤ gg β N t * ‖dt t‖ ^ (dk 𝕜 * (1 / 2 : ℝ)) := by
  have h := SchwartzFiniteDifferences₂.gg_zero_em β t
  simp only [gg, pow_zero, inv_one, Finset.prod_const_one, mul_one] at h
  have p := fun a => (B.iwasawaDiag_pos (GodementSections.em t) a).le
  have q := EuclideanFourierIntegrals.gauge_nonneg_gl β 0 t
  simp only [gg, pow_zero, inv_one, Finset.prod_const_one, mul_one] at q
  rw [gg, gg, h, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ q) (by positivity)
  refine (GaugeIntegrability₃.prod_inj_le _ (fun x => by have := p x.1.1; have := p x.1.2; positivity) (fun x => inv_le_one_of_one_le₀
    (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (p _) (p _)))))
    (fun x : NP n => (⟨(x.1.1.castSucc, x.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.2 x.2⟩ : NP (n + 1)))
    fun x y e => ?_).trans (le_of_eq ?_)
  · simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.castSucc_inj] at e; exact Subtype.ext (Prod.ext e.1 e.2)
  · simp only [(SchwartzFiniteDifferences₂.iwasawaDiagonal_blockEmbed t).1]
theorem sup_em (u : G 𝕜 n) : SymplecticTransfer.supA (GodementSections.em u).val = SymplecticTransfer.supA u.val := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup _ u
theorem wh_comp_em_mul_ab {b α} {W : G 𝕜 (n + 1) → ℂ} (h : WhittakerWithSharpGauge b α W) : WhittakerWithSharpGauge b α fun m => W (GodementSections.em m) * ab (dt m) (-(1 / 2)) := by
  refine ⟨(h.cont.comp GaugeIntegrability₃.em_cont).mul (G4.continuous_absPow_det _), fun u hu g => ?_, fun ε e N => ?_⟩
  · simp only [SchwartzFiniteDifferences₂.em_mul, h.ne (GodementSections.em u) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu), EuclideanFourierIntegrals.glDet_unipotent_mul hu, mul_assoc, sup_em]
  · obtain ⟨C, hC⟩ := h.bd ε e N
    refine ⟨|C|, fun g => ?_⟩
    have p := norm_pos_iff.2 (EuclideanFourierIntegrals.glDet_ne_zero g)
    have := EuclideanFourierIntegrals.gauge_nonneg_gl (α + ε) N (GodementSections.em g)
    rw [norm_mul, EuclideanFourierIntegrals.ab_nrm (EuclideanFourierIntegrals.glDet_ne_zero g)]
    calc _ ≤ |C| * (gg (α + ε) N g * ‖dt g‖ ^ (dk 𝕜 * (1 / 2 : ℝ))) * ‖dt g‖ ^ (dk 𝕜 * (-(1 / 2) : ℂ).re) := by
          gcongr
          exact (hC _).trans (mul_le_mul (le_abs_self _) (whittakerGauge_blockEmbedding_le _ _ _) this (abs_nonneg _))
      _ = _ := by rw [mul_assoc, mul_assoc, ← Real.rpow_add p]; simp
theorem whittaker_gauge_mul_schwartz_lastRow {b α} {W : G 𝕜 n → ℂ} (h : WhittakerWithSharpGauge b α W) (Θ : SchwartzMap (Fin n → 𝕜) ℂ) : WhittakerWithSharpGauge b α fun m => W m * Θ (lr m) := by
  refine ⟨h.cont.mul (Θ.continuous.comp EuclideanFourierIntegrals.lr_c), fun u hu g => ?_, fun ε e N => ?_⟩
  · simp only [h.ne _ hu, EuclideanFourierIntegrals.lr_uni hu, mul_assoc]
  · obtain ⟨C, hC⟩ := h.bd ε e N
    refine ⟨SchwartzMap.seminorm ℝ 0 0 Θ * C, fun g => ?_⟩
    rw [norm_mul, mul_comm, mul_assoc]
    exact mul_le_mul (Θ.norm_le_seminorm ℝ _) (hC g) (norm_nonneg _) (apply_nonneg _ _)
theorem integrable_rankinSelberg_integrand_at_one (hI : IwasawaMeasureFormula) {b b' α} {V V' : G 𝕜 n → ℂ} (h0 : 0 ≤ α) (h1 : α < 1 / 2) (h : WhittakerWithSharpGauge b α V) (h' : WhittakerWithSharpGauge b' α V')
    (Θ : SchwartzMap (Fin n → 𝕜) ℂ) : Integrable (fun m => V m * V' m * Θ (lr m) * ab (dt m) 1) (νS 𝕜 n) := by
  obtain ⟨N, -, i⟩ := (gauge_integrable_of_iwasawaMeasureFormula hI 𝕜 n (α + (1 / 2 - α) / 2) (α + (1 / 2 - α) / 2) 1 (by linarith) (by linarith)).1 (by linarith)
  obtain ⟨C, hC⟩ := h.bd ((1 / 2 - α) / 2) (by linarith) N
  obtain ⟨C', hC'⟩ := h'.bd ((1 / 2 - α) / 2) (by linarith) 0
  obtain ⟨D, D0, hD⟩ := (SchwartzFiniteDifferences₂.isContinuousRapidlyDecreasing_schwartz Θ).2 N
  refine (i.const_mul (C * C' * D)).mono' (((h.cont.mul h'.cont).mul (Θ.continuous.comp EuclideanFourierIntegrals.lr_c)).mul (G4.continuous_absPow_det _)).aestronglyMeasurable
    (.of_forall fun m => ?_)
  rw [norm_mul, norm_mul, norm_mul, EuclideanFourierIntegrals.ab_nrm (EuclideanFourierIntegrals.glDet_ne_zero m), Complex.one_re]
  have a1 := (norm_nonneg _).trans (hC m)
  have a2 := (norm_nonneg _).trans (hC' m)
  calc _ ≤ _ * _ * _ * ‖dt m‖ ^ ((dk 𝕜 : ℝ) * 1) := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul (hC m) (hC' m) (norm_nonneg _) a1) (hD _) (norm_nonneg _) (mul_nonneg a1 a2)) (by positivity)
    _ = _ := by unfold SchwartzFiniteDifferences₂.ph0; ring
def mvE (x : G 𝕜 n) : (Fin n → 𝕜) ≃L[ℝ] (Fin n → 𝕜) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y => x.val *ᵥ y
    invFun := fun y => (x⁻¹).val *ᵥ y
    map_add' := mulVec_add _
    map_smul' := fun c y => mulVec_smul _ c y
    left_inv := fun y => by simp only [mulVec_mulVec, ← Units.val_mul]; simp
    right_inv := fun y => by simp only [mulVec_mulVec, ← Units.val_mul]; simp }
def fx (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (x : G 𝕜 n) : SchwartzMap (Fin n → 𝕜) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mvE x) (EuclideanFourierIntegrals.schwartzProdSlice (EuclideanFourierIntegrals.mv x) (EuclideanFourierIntegrals.cS Φ))
theorem fx_apply₂ (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (x : G 𝕜 n) (y) : fx Φ x y = Φ (EuclideanFourierIntegrals.snc (EuclideanFourierIntegrals.mv x) (x.val *ᵥ y)) := rfl
theorem pY_eq_ab_mul_ftS_fx (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (x : G 𝕜 n) (ξ) : EuclideanFourierIntegrals.pY b Φ (EuclideanFourierIntegrals.mv x) (ξ ᵥ* (x⁻¹).val) =
    ab (dt x) 1 * (((dk 𝕜 : ℂ) ^ n)⁻¹ * SchwartzFourierTransform.ftS b (fx Φ x) ξ) := by
  have c := (EuclideanFourierIntegrals.schwartzProdSlice (EuclideanFourierIntegrals.mv x) (EuclideanFourierIntegrals.cS Φ)).continuous
  rw [EuclideanFourierIntegrals.pY, GaugeTorusIntegral.int_mv x (f := fun y => Φ (EuclideanFourierIntegrals.snc (EuclideanFourierIntegrals.mv x) y) * ps b ((ξ ᵥ* (x⁻¹).val) ⬝ᵥ y))
    (c.mul ((EuclideanFourierIntegrals.ps_c b).comp (by fun_prop))), SchwartzFourierTransform.coe_schwartzFourierTransform, ← EuclideanFourierIntegrals.integral_mul_ps_eq_inv_mul_ft]
  simp only [fx_apply₂, ← dotProduct_mulVec, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
theorem parseval (b : Bool) (φ ψ : SchwartzMap (Fin n → 𝕜) ℂ) :
    ∫ ξ, SchwartzFourierTransform.ftS b φ ξ * SchwartzFourierTransform.ftS (!b) ψ ξ = (dk 𝕜 : ℂ) ^ n * ((dk 𝕜 : ℂ) ^ n)⁻¹ * ∫ y, φ y * ψ y := by
  set Θ := SchwartzFourierTransform.ftS (!b) ψ
  have e : ft b Θ = ψ := by
    have := SchwartzFourierTransform.schwartz_fourier_inversion (!b) ψ
    rw [Bool.not_not] at this; rw [← SchwartzFourierTransform.coe_schwartzFourierTransform, this]
  have i : Integrable (Function.uncurry fun (ξ y : Fin n → 𝕜) => Θ ξ * φ y * ps b (y ⬝ᵥ ξ)) (volume.prod volume) :=
    ((SchwartzFourierTransform.schwartz_integrable_addHaar _ Θ).mul_prod (SchwartzFourierTransform.schwartz_integrable_addHaar _ φ)).mul_bdd (c := 1) ((EuclideanFourierIntegrals.ps_c b).comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun p => (EuclideanFourierIntegrals.ps_nrm _ _).le)
  have := integral_integral_swap i
  simp only [SchwartzFourierTransform.coe_schwartzFourierTransform b, ft, Fintype.card_fin, mul_assoc, integral_const_mul]
  congr 1
  simp only [mul_assoc, integral_const_mul] at this
  simp only [mul_comm _ (Θ _)]
  rw [this, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [mul_left_comm (Θ _), integral_const_mul, EuclideanFourierIntegrals.integral_mul_ps_eq_inv_mul_ft, e]; ring
theorem godementWhittaker_pairing_eq_integral_fourier (hI : IwasawaMeasureFormula) (C : CF 𝕜) (i u) {b α} {W w : G 𝕜 n → ℂ} (h0 : 0 ≤ α) (h1 : α < 1 / 2) (hu : |u.re| ≤ α) (h : WhittakerWithSharpGauge b α W)
    (h' : WhittakerWithSharpGauge (!b) α w) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) : AdjacentRankRankinSelbergIntegral 1 (God b (C.ch i u) W Φ) w = ((dk 𝕜 : ℂ) ^ n)⁻¹ *
      ∫ x, (C.ch i u (dt x) * ab (dt x) ((n + 1) / 2)) * EqualRankRankinSelbergIntegral 1 (rt x⁻¹ W) w (SchwartzFourierTransform.ftS (!b) (fx Φ x)) ∂μG 𝕜 n := by
  have q := C.qc i u
  have hk := (EuclideanFourierIntegrals.fk 𝕜 n Φ).1 (!b)
  have := abs_le.1 hu
  rw [EuclideanFourierIntegrals.zetaIntegral_godement_eq_double_integral (s := 1) (r := u.re + 1) (χs := fun x => C.ch i u x * ab x 1) hI (gauge_integrable_of_iwasawaMeasureFormula hI) h0 h0 h h' hk ((C.ms _ _).mul (EuclideanFourierIntegrals.measurable_absPow _)) q.one q.mul
    (fun _ _ => rfl) (fun x hx => by
      rw [norm_mul, (GaugeTorusIntegral.XC_ch_re C i u).nm x hx, EuclideanFourierIntegrals.ab_nrm hx, ← Real.rpow_add (norm_pos_iff.2 hx), ← mul_add]; rfl)
    (by simp; linarith) (by linarith), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← ((hI 𝕜 n).2.2.2.2.2.2.2 (fun t => EuclideanFourierIntegrals.DoubleZetaIntegrand W w id (EuclideanFourierIntegrals.pY (!b) Φ) 1 (fun x => C.ch i u x * ab x 1) t x)
    (EuclideanFourierIntegrals.measurable_uncurry_FF h.cont h'.cont continuous_id hk ((C.ms _ _).mul (EuclideanFourierIntegrals.measurable_absPow _))).of_uncurry_right fun v hv t => by
      simp only [EuclideanFourierIntegrals.DoubleZetaIntegrand, id, mul_assoc v, h.ne v hv, h'.ne v hv, EuclideanFourierIntegrals.lr_uni hv, EuclideanFourierIntegrals.glDet_unipotent_mul hv]
      rw [mul_mul_mul_comm (ps b _), EuclideanFourierIntegrals.ps_neg, one_mul]).1 x⁻¹, EqualRankRankinSelbergIntegral, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun m => ?_)
  have e1 : ab (dt (m * x⁻¹)) 1 * ab (dt x) 1 = ab (dt m) 1 := by rw [← EuclideanFourierIntegrals.ab_mul, ← EuclideanFourierIntegrals.determinant_map_mul]; simp
  have e2 : ab (dt x) ((n + 1) / 2) = ab (dt x) 1 * ab (dt x) ((n - 1) / 2) := by
    rw [← EuclideanFourierIntegrals.ab_add (EuclideanFourierIntegrals.glDet_ne_zero _)]; congr 1; ring
  simp only [EuclideanFourierIntegrals.DoubleZetaIntegrand, id, inv_mul_cancel_right, lr_mul, pY_eq_ab_mul_ftS_fx, rt, e2, ← e1]; ring
end CyclicBaseChange.I.MirabolicUnfoldingIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.MirabolicUnfoldingIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory
open SymplecticTransfer (rt)
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem int_tr (f : G 𝕜 n → ℂ) : ∫ k : MaximalCompactGL 𝕜 n, f (tr k.1) ∂hm _ = ∫ k : MaximalCompactGL 𝕜 n, f k ∂hm _ := by
  let τ : MaximalCompactGL 𝕜 n ≃ₜ* MaximalCompactGL 𝕜 n :=
    { toFun k := ⟨_, SchwartzFiniteDifferences.tr_K k.2⟩, invFun k := ⟨_, SchwartzFiniteDifferences.tr_K k.2⟩
      left_inv k := Subtype.ext (SchwartzFiniteDifferences₂.tr_tr _), right_inv k := Subtype.ext (SchwartzFiniteDifferences₂.tr_tr _)
      map_mul' a b := Subtype.ext (EuclideanFourierIntegrals.tr_mul _ _)
      continuous_toFun := (EuclideanFourierIntegrals.tr_c.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (EuclideanFourierIntegrals.tr_c.comp continuous_subtype_val).subtype_mk _ }
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  have := τ.isHaarMeasure_map (hm _)
  have := Measure.isProbabilityMeasure_map (μ := hm (MaximalCompactGL 𝕜 n)) τ.continuous.measurable.aemeasurable
  have m1 : MeasurePreserving τ.toHomeomorph.toMeasurableEquiv (hm _) (hm _) :=
    ⟨τ.continuous.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((hm _).map τ) _⟩
  exact m1.integral_comp' fun k => f k.1
theorem tr_em (k : G 𝕜 n) : tr (GodementSections.em k) = GodementSections.em (tr k) := Units.ext (by
  show ((GodementSections.em k)⁻¹).valᵀ = _
  rw [GodementSections.em, ← map_inv]
  apply Jac.matrix_ext_castSucc_last <;> intros <;> simp only [transpose_apply, GodementSections.em, Jac.blockEmbedding_castSucc_castSucc, Jac.blockEmbedding_castSucc_last, Jac.blockEmbedding_last_castSucc, Jac.blockEmbedding_last_last]
  rfl)
theorem transposeInv_unipotent (y : Fin n → 𝕜) : tr (nb n (I.ps 𝕜 n (-y))) = SchwartzFiniteDifferences₂.xu y := Units.ext (by
  show (1 - nM n (I.ps 𝕜 n (-y)))ᵀ = _
  rw [SchwartzFiniteDifferences₂.xu_eq_uG_cat]
  apply Jac.matrix_ext_castSucc_last <;> intros <;> simp [nM, Jac.e11, Jac.e12, Jac.e21, Jac.e22, Jac.uG0, one_apply, I.ps, I.ix, eq_comm,
    Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, ← not_lt])
def IsLowerModulusEquivariant (F : G 𝕜 n → ℂ) : Prop := Continuous F ∧ ∀ b g : G 𝕜 n, b.valᵀ.BlockTriangular id →
  F (b * g) = (∏ a, ab (b.val a a) (-rhoB n a) * ab (b.val a a) (-rhoB n a)) * F g
theorem nrm_ab {x : 𝕜} (hx : x ≠ 0) {s : ℂ} (hs : s.im = 0) : (‖ab x s‖ : ℂ) = ab x s := by
  rw [EuclideanFourierIntegrals.ab_nrm hx, Complex.ofReal_cpow (norm_nonneg _), ab]
  congr 1; apply Complex.ext <;> simp [hs]
theorem IsLowerModulusEquivariant.nrm {F : G 𝕜 n → ℂ} (h : IsLowerModulusEquivariant F) : IsLowerModulusEquivariant fun g => (‖F g‖ : ℂ) := ⟨by have := h.1; fun_prop, fun b g hb => by
  simp only [h.2 b g hb, norm_mul, norm_prod, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun a _ => by rw [nrm_ab (G4.low_diag hb a) (by simp [rhoB])]⟩
theorem IsLowerModulusEquivariant.eqD {F : G 𝕜 n → ℂ} (h : IsLowerModulusEquivariant F) : EqD fun g => F (tr g) := fun b g hb => by
  have t := Loc.tri_inv hb
  beta_reduce
  rw [EuclideanFourierIntegrals.tr_mul, h.2 (tr b) _ t.1]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  have d := Loc.tri_ne hb a
  show ab ((b⁻¹).val a a) _ * ab ((b⁻¹).val a a) _ = _
  rw [t.2, G4.ab_inv d, ← EuclideanFourierIntegrals.ab_add d, ab]; congr 1; ring
theorem bc0 : ∃ c : ℂ, c ≠ 0 ∧ ∀ F : G 𝕜 (n + 1) → ℂ, IsLowerModulusEquivariant F →
    Integrable (fun y => ∫ κ : MaximalCompactGL 𝕜 n, F (GodementSections.em κ.1 * SchwartzFiniteDifferences₂.xu y) ∂hm _) ∧
    ∫ k : MaximalCompactGL 𝕜 (n + 1), F k ∂hm _ = c * ∫ y, ∫ κ : MaximalCompactGL 𝕜 n, F (GodementSections.em κ.1 * SchwartzFiniteDifferences₂.xu y) ∂hm _ := by
  let e : (Fin n → 𝕜) ≃L[ℝ] (LowerLeftBlockIndex (n + 1) n → 𝕜) := (ContinuousLinearEquiv.neg ℝ).trans ((I.ps 𝕜 n).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  have := isProbabilityMeasure_hm (MaximalCompactInterLevi 𝕜 (n + 1) n)
  obtain ⟨c, c0, h⟩ := big (𝕜 := 𝕜) (n + 1) n (volume.map e) (e.isAddHaarMeasure_map _)
  refine ⟨c, by exact_mod_cast c0.ne', fun F hF => ?_⟩
  have cF : Continuous fun g => F (tr g) := hF.1.comp EuclideanFourierIntegrals.tr_c
  obtain ⟨i, k⟩ := h _ cF hF.eqD
  have q : ∀ y, ∫ k : MaximalCompactInterLevi 𝕜 (n + 1) n, F (tr (k.1 * nb n (e y))) ∂hm _ = ∫ κ : MaximalCompactGL 𝕜 n, F (GodementSections.em κ.1 * SchwartzFiniteDifferences₂.xu y) ∂hm _ := fun y => by
    rw [I.integral_maximalCompactInterLevi_eq cF hF.eqD, ← int_tr fun κ => F (GodementSections.em κ * SchwartzFiniteDifferences₂.xu y)]
    simp only [← GaugeIntegrability₃.em_eq, EuclideanFourierIntegrals.tr_mul, tr_em, ← transposeInv_unipotent]; rfl
  have me := e.toHomeomorph.measurableEmbedding
  refine ⟨?_, ?_⟩
  · simp only [← q]; exact me.integrable_map_iff.1 i.integral_prod_left
  · rw [← int_tr F, ← funext q]; exact k.trans (congrArg _ (me.integral_map _))
theorem bc : ∃ c : ℂ, c ≠ 0 ∧ ∀ F : G 𝕜 (n + 1) → ℂ, IsLowerModulusEquivariant F →
    Integrable (fun p : (Fin n → 𝕜) × MaximalCompactGL 𝕜 n => F (GodementSections.em p.2.1 * SchwartzFiniteDifferences₂.xu p.1)) (volume.prod (hm _)) ∧
    ∫ k : MaximalCompactGL 𝕜 (n + 1), F k ∂hm _ = c * ∫ p : (Fin n → 𝕜) × MaximalCompactGL 𝕜 n, F (GodementSections.em p.2.1 * SchwartzFiniteDifferences₂.xu p.1) ∂volume.prod (hm _) := by
  obtain ⟨c, c0, h⟩ := bc0 (𝕜 := 𝕜) (n := n)
  refine ⟨c, c0, fun F hF => ?_⟩
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have e := @GaugeIntegrability₃.em_cont 𝕜 _ n
  have x := @SchwartzFiniteDifferences₂.continuous_xu 𝕜 _ n
  have f := hF.1
  have i : Integrable (fun p : (Fin n → 𝕜) × MaximalCompactGL 𝕜 n => F (GodementSections.em p.2.1 * SchwartzFiniteDifferences₂.xu p.1)) (volume.prod (hm _)) := by
    refine (integrable_prod_iff (Continuous.aestronglyMeasurable (by fun_prop))).2 ⟨.of_forall fun y => A.int_K (by fun_prop), ?_⟩
    have := (h _ hF.nrm).1.re
    simpa only [integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re] using this
  exact ⟨i, by rw [integral_prod _ i, (h F hF).2]⟩
end
variable {n : ℕ}
theorem norm_complexCharacter_eq_complexCharacter (l u) {x : ℂ} (hx : x ≠ 0) : (‖chC l u x‖ : ℂ) = chC 0 u.re x := by
  rw [show ‖chC l u x‖ = _ from G4.norm_characterFamily_eq_rpow GindikinKarpelevichCone.cfC l u hx, Complex.ofReal_cpow (norm_nonneg _), chC]; simp [dk]
theorem lsec_norm {l μ} {f : Fn n} (h : IsLowerBorelSection (chs l μ n) f) : IsLowerBorelSection (chs 0 (fun a => (μ a).re) n) fun g => (‖f g‖ : ℂ) :=
  ⟨Complex.continuous_ofReal.comp h.1.norm, fun b g hb => by
    simp only [h.2 b g hb, norm_mul, norm_prod, Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    exact Finset.prod_congr rfl fun a _ => by
      rw [nrm_ab (G4.low_diag hb a) (by simp [rhoB]), chs, norm_complexCharacter_eq_complexCharacter _ _ (G4.low_diag hb a)]; rfl⟩
theorem isLowerModulusEquivariant_mul {l μ l' μ'} {f h : Fn n} (hf : IsLowerBorelSection (chs l μ n) f) (hh : IsLowerBorelSection (chs l' μ' n) h) (e : ∀ a, l a + l' a = 0)
    (e' : ∀ a, μ a + μ' a = 0) : IsLowerModulusEquivariant fun g => f g * h g := ⟨hf.1.mul hh.1, fun b g hb => by
  beta_reduce
  rw [hf.2 b g hb, hh.2 b g hb, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun a _ => by
    rw [mul_mul_mul_comm, chs, chs, Loc.chC_mul _ _ _ _ (G4.low_diag hb a), e, e']; simp [chC]⟩
def lm (n : ℕ) (l : ℤ) (u : ℂ) (x : Gc n) : ℂ := chC l u (dt x) * ab (dt x) ((n + 1) / 2)
def AA (l : ℤ) (u : ℂ) (f : Fn n) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (p : (Fin n → ℂ) × MaximalCompactGL ℂ n) (x : Gc n) : ℂ := fx Φ x p.1 * f (p.2.1 * x⁻¹) * lm n l u x
theorem godement_double_integrand_eq (l u) (f : Fn n) (Φ) (p x) : AA l u f Φ p x = G4.pf n (chC l u) (GodementSections.em p.2.1 * SchwartzFiniteDifferences₂.xu p.1) *
    G4.GodementSectionIntegrand (chC l u) f Φ (GodementSections.em p.2.1 * SchwartzFiniteDifferences₂.xu p.1) (x * p.2.1⁻¹) := by
  obtain ⟨y, k, hk⟩ := p
  have e : hy (x * k⁻¹) 0 (GodementSections.em k * SchwartzFiniteDifferences₂.xu y) = EuclideanFourierIntegrals.snc (EuclideanFourierIntegrals.mv x) (x.val *ᵥ y) := by
    have : G4.P0 (x * k⁻¹) 0 * (GodementSections.em k * SchwartzFiniteDifferences₂.xu y).val = G4.P0 x (x.val *ᵥ y) := by
      rw [Units.val_mul, ← Matrix.mul_assoc, G4.P0_em, inv_mul_cancel_right, SchwartzFiniteDifferences₂.xu_eq_uG_cat, G4.blockRow_mul_unitriangular]
    exact this
  have d : ‖dt k‖ = 1 := Jac.K_det hk
  have c : chC l u (dt k) * chC l u (dt (x * k⁻¹)) = chC l u (dt x) := by
    rw [show ∀ a b, chC l u a * chC l u b = chC l u (a * b) from fun a b => ((Loc.complexCharHom l u).map_mul a b).symm, mul_comm, ← EuclideanFourierIntegrals.determinant_map_mul]; simp
  simp only [AA, G4.pf, G4.GodementSectionIntegrand, e, fx_apply₂, lm, _root_.mul_inv_rev, inv_inv, ← c, EuclideanFourierIntegrals.determinant_map_mul (GodementSections.em k), EuclideanFourierIntegrals.glDet_blockEmbed, SchwartzFiniteDifferences₂.dt_xu_eq_one, mul_one]
  simp only [EuclideanFourierIntegrals.determinant_map_mul, EuclideanFourierIntegrals.glDet_inv, ab, norm_mul, norm_inv, d]; simp; ring
theorem continuous_godement_double_integrand (l u) {f : Fn n} (hf : Continuous f) (Φ) : Continuous fun q : ((Fin n → ℂ) × MaximalCompactGL ℂ n) × Gc n => AA l u f Φ q.1 q.2 := by
  have m := @EuclideanFourierIntegrals.mv_c ℂ _ n
  refine (((EuclideanFourierIntegrals.cS Φ).continuous.comp (f := fun q : ((Fin n → ℂ) × MaximalCompactGL ℂ n) × Gc n => (EuclideanFourierIntegrals.mv q.2, q.2.val *ᵥ q.1.1)) ?_).mul (hf.comp (by fun_prop))).mul
    (((G4.continuous_character_comp_dt (GindikinKarpelevichCone.cfC.qc l u)).mul (G4.continuous_absPow_det _)).comp continuous_snd)
  exact (m.comp continuous_snd).prodMk (Continuous.matrix_mulVec (by fun_prop) (by fun_prop))
theorem maj (hI : IwasawaMeasureFormula) {l μ α} (hS : Sm α μ (n + 1)) {f : Fn n} (hf : IsLowerBorelSection (chs l μ n) f) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) :
    IsLowerBorelSection (chs l μ (n + 1)) (GodementSection (chC (l n) (μ n)) f Φ) ∧ ∃ F, IsLowerBorelSection (chs 0 (fun a => (μ a).re) (n + 1)) F ∧ ∀ p,
      Integrable (AA (l n) (μ n) f Φ p) (μG ℂ n) ∧ GodementSection (chC (l n) (μ n)) f Φ (GodementSections.em p.2.1 * SchwartzFiniteDifferences₂.xu p.1) = ∫ x, AA (l n) (μ n) f Φ p x ∂μG ℂ n ∧
      F (GodementSections.em p.2.1 * SchwartzFiniteDifferences₂.xu p.1) = (∫ x, ‖AA (l n) (μ n) f Φ p x‖ ∂μG ℂ n : ℝ) := by
  have := (hI ℂ n).2.2.2.1
  have hχ : ∀ (a : Fin n) x, x ≠ 0 → ‖chs l μ n a x‖ = ‖x‖ ^ ((dk ℂ : ℝ) * (μ a).re) := fun a x hx => G4.norm_characterFamily_eq_rpow GindikinKarpelevichCone.cfC (l a) (μ a) hx
  have hσ : ∀ a : Fin n, (μ a).re - 1 < (μ n).re := fun a => by
    have ha := abs_le.1 (hS.2.2 a (by omega))
    have hn := abs_le.1 (hS.2.2 n (by omega))
    linarith [ha.2, hn.1, hS.2.1]
  have q := GindikinKarpelevichCone.cfC.qc (l n) (μ n)
  have q0 := GindikinKarpelevichCone.cfC.qc (0 : ℤ) (μ n).re
  have hc := G4.continuous_godementSectionIntegrand q hf.1 Φ
  have dom := fun S => G4.godementSectionIntegrand_dominated_on_compact (S := S) hI GindikinKarpelevichCone.cfC (l n) (μ n) hf hχ hσ Φ
  have e : ∀ g, GodementSection (chC 0 (μ n).re) (fun g => (‖f g‖ : ℂ)) (fun ξ => (‖Φ ξ‖ : ℂ)) g =
      (‖G4.pf n (chC (l n) (μ n)) g‖ * ∫ h, ‖G4.GodementSectionIntegrand (chC (l n) (μ n)) f Φ g h‖ ∂μG ℂ n : ℝ) := fun g => by
    rw [Complex.ofReal_mul, ← integral_complex_ofReal]
    have a1 : ∀ g : Gc (n + 1), (‖ab (dt g) (n / 2)‖ : ℂ) = ab (dt g) (n / 2) := fun g => nrm_ab (EuclideanFourierIntegrals.glDet_ne_zero _) (by simp)
    have a2 : ∀ g : Gc n, (‖ab (dt g) ((n + 1) / 2)‖ : ℂ) = ab (dt g) ((n + 1) / 2) := fun g => nrm_ab (EuclideanFourierIntegrals.glDet_ne_zero _) (by simp)
    simp only [GodementSection, G4.pf, G4.GodementSectionIntegrand, norm_mul, Complex.ofReal_mul, norm_complexCharacter_eq_complexCharacter _ _ (EuclideanFourierIntegrals.glDet_ne_zero _), a1, a2]
  refine ⟨⟨G4.godementSection_cont hI GindikinKarpelevichCone.cfC (l n) (μ n) hf hχ hσ Φ, fun b g hb => G4.godementSection_mul (χw := chs l μ (n + 1)) q
    (fun x hx => G4.qc_ne q hx) (fun a => rfl) rfl Φ hf hb g⟩, GodementSection (chC 0 (μ n).re) (fun g => (‖f g‖ : ℂ)) (fun ξ => (‖Φ ξ‖ : ℂ)),
    ⟨?_, fun b g hb => G4.godementSection_mul (χw := chs 0 (fun a => (μ a).re) (n + 1)) q0 (fun x hx => G4.qc_ne q0 hx) (fun a => rfl) rfl _
      (lsec_norm hf) hb g⟩, fun p => ⟨?_, ?_, ?_⟩⟩
  · rw [funext e]
    refine Complex.continuous_ofReal.comp (((G4.continuous_character_comp_dt q).mul (G4.continuous_absPow_det _)).norm.mul (continuous_iff_continuousAt.2 fun g0 => ?_))
    obtain ⟨S, hS, hg0⟩ := exists_compact_mem_nhds g0
    obtain ⟨bd, ib, hb⟩ := dom S hS
    refine continuousAt_of_dominated (bound := bd) (Eventually.of_forall fun g => ?_)
      (Filter.mem_of_superset hg0 fun g hg => ae_of_all _ fun h => by rw [norm_norm]; exact hb g hg h) ib (ae_of_all _ fun h => ?_)
    · exact (hc.comp (Continuous.prodMk continuous_const continuous_id)).norm.aestronglyMeasurable
    · exact (hc.comp (Continuous.prodMk continuous_id continuous_const)).norm.continuousAt
  · obtain ⟨bd, ib, hb⟩ := dom _ (isCompact_singleton (x := GodementSections.em p.2.1 * SchwartzFiniteDifferences₂.xu p.1))
    rw [funext (godement_double_integrand_eq _ _ f Φ p)]
    exact ((ib.mono' (hc.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
      (ae_of_all _ (hb _ rfl))).comp_mul_right _).const_mul _
  · simp only [godement_double_integrand_eq, integral_const_mul, G4.godementSection_eq]
    rw [integral_mul_right_eq_self (G4.GodementSectionIntegrand _ f Φ _)]
  · simp only [godement_double_integrand_eq, e, norm_mul, integral_const_mul]
    rw [integral_mul_right_eq_self (fun h => ‖G4.GodementSectionIntegrand _ f Φ _ h‖)]
theorem sec (hI : IwasawaMeasureFormula) : ∃ c : ℂ, c ≠ 0 ∧ ∀ l μ α, Sm α μ (n + 1) → ∀ f h : Fn n, IsLowerBorelSection (chs l μ n) f → IsLowerBorelSection (chs (-l) (-μ) n) h →
    ∀ Φ Φ' : SchwartzMatrixSpace ℂ n (n + 1), pr (GodementSection (chC (l n) (μ n)) f Φ) (GodementSection (chC (-l n) (-μ n)) h Φ') = c * ∫ x, ∫ x',
      lm n (l n) (μ n) x * lm n (-l n) (-μ n) x' * ((∫ y, fx Φ x y * fx Φ' x' y) * pr (rt x⁻¹ f) (rt x'⁻¹ h)) ∂μG ℂ n ∂μG ℂ n := by
  obtain ⟨c, c0, H⟩ := bc (𝕜 := ℂ) (n := n)
  refine ⟨c, c0, fun l μ α hS f h hf hh Φ Φ' => ?_⟩
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  obtain ⟨s1, F, t1, a1⟩ := maj hI hS hf Φ
  obtain ⟨s2, F', t2, a2⟩ := maj hI (l := -l) (μ := -μ) (α := α) ⟨hS.1, hS.2.1, by simpa using hS.2.2⟩ hh Φ'
  replace s2 : IsLowerBorelSection (chs (-l) (-μ) (n + 1)) (GodementSection (chC (-l n) (-μ n)) h Φ') := s2
  simp only [Pi.neg_apply l, Pi.neg_apply μ n] at a2
  have c1 := continuous_godement_double_integrand (l n) (μ n) hf.1 Φ
  have c2 := continuous_godement_double_integrand (-l n) (-μ n) hh.1 Φ'
  have cc : Continuous (Function.uncurry fun (p : (Fin n → ℂ) × MaximalCompactGL ℂ n) (q : Gc n × Gc n) =>
      AA (l n) (μ n) f Φ p q.1 * AA (-l n) (-μ n) h Φ' p q.2) :=
    (c1.comp (f := fun z : ((Fin n → ℂ) × MaximalCompactGL ℂ n) × Gc n × Gc n => (z.1, z.2.1)) (by fun_prop)).mul
      (c2.comp (f := fun z : ((Fin n → ℂ) × MaximalCompactGL ℂ n) × Gc n × Gc n => (z.1, z.2.2)) (by fun_prop))
  have i : Integrable (Function.uncurry fun (p : (Fin n → ℂ) × MaximalCompactGL ℂ n) (q : Gc n × Gc n) =>
      AA (l n) (μ n) f Φ p q.1 * AA (-l n) (-μ n) h Φ' p q.2) ((volume.prod (hm _)).prod ((μG ℂ n).prod (μG ℂ n))) := by
    refine (integrable_prod_iff cc.aestronglyMeasurable).2 ⟨.of_forall fun p => (a1 p).1.mul_prod (a2 p).1, ?_⟩
    refine (H _ (isLowerModulusEquivariant_mul t1 t2 (by simp) (by simp))).1.re.congr (.of_forall fun p => ?_)
    simp only [(a1 p).2.2, (a2 p).2.2, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, Function.uncurry, norm_mul]
    exact (integral_prod_mul _ _).symm
  refine (H _ (isLowerModulusEquivariant_mul s1 s2 (by simp) (by simp))).2.trans (congrArg _ ?_)
  simp only [(a1 _).2.1, (a2 _).2.1, ← integral_prod_mul]
  refine (integral_integral_swap i).trans ((integral_prod _ i.integral_prod_right).trans ?_)
  congr 1; funext x; congr 1; funext x'
  rw [pr, ← integral_prod_mul, ← integral_const_mul]
  congr 1; funext p; simp only [rt, AA, Function.uncurry, Function.comp, Prod.swap]; ring
end CyclicBaseChange.I.MirabolicUnfoldingIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.MirabolicUnfoldingIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory
open SymplecticTransfer (rt)
variable {n : ℕ}
theorem exists_zetaIntegral_one_eq_mul_integral (hI : IwasawaMeasureFormula) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : Bool) (α : ℝ) (V V' : Fn n) (β : ℂ), 0 ≤ α → α < 1 / 2 → WhittakerWithSharpGauge b α V → WhittakerWithSharpGauge (!b) α V' →
    (∀ g, bt (rt g V) (rt g V') = β) → ∀ Θ Θ' : SchwartzMap (Fin n → ℂ) ℂ,
      EqualRankRankinSelbergIntegral 1 V' (fun m => V m * Θ (lr m)) Θ' = c * β * ∫ ξ, Θ ξ * Θ' ξ := by
  cases n with
  | zero =>
    have hU : Unique (Gc 0) := ⟨⟨1⟩, fun g => Units.ext (Subsingleton.elim _ _)⟩
    have := isProbabilityMeasure_hm (MaximalCompactGL ℂ 0)
    have e : νS ℂ 0 univ = 1 := by
      have := nu_l (𝕜 := ℂ) (n := 0) (f := fun _ => 1) measurable_const
      simpa [rw', volume_pi] using this
    refine ⟨1, one_ne_zero, fun b α V V' β _ _ _ _ h Θ Θ' => ?_⟩
    obtain ⟨_, a1⟩ : ∃ a, ∀ ξ, Θ ξ = a := ⟨Θ 0, fun ξ => congrArg Θ (Subsingleton.elim _ _)⟩
    obtain ⟨_, a2⟩ : ∃ a, ∀ ξ, Θ' ξ = a := ⟨Θ' 0, fun ξ => congrArg Θ' (Subsingleton.elim _ _)⟩
    obtain ⟨_, a3⟩ : ∃ a, ∀ ξ, V ξ = a := ⟨V 1, fun ξ => congrArg V (Subsingleton.elim _ _)⟩
    obtain ⟨_, a4⟩ : ∃ a, ∀ ξ, V' ξ = a := ⟨V' 1, fun ξ => congrArg V' (Subsingleton.elim _ _)⟩
    rw [← h 1, EqualRankRankinSelbergIntegral, integral_unique, integral_unique]
    simp [Measure.real, e, volume_pi, bt, rt, dt, ab, a1, a2, a3, a4]
    ring
  | succ n =>
    obtain ⟨c, c0, H⟩ := pb (𝕜 := ℂ) (n := n) hI
    refine ⟨c, c0, fun b α V V' β h0 h1 h h' hβ Θ Θ' => ?_⟩
    have e : (fun m => V' m * (V m * Θ (lr m)) * Θ' (lr m) * ab (dt m) 1) =
      fun m => V m * V' m * (Θ (lr m) * Θ' (lr m)) * ab (dt m) 1 := funext fun m => by ring
    have i := integrable_rankinSelberg_integrand_at_one hI h0 h1 h' (whittaker_gauge_mul_schwartz_lastRow h Θ) Θ'
    rw [EqualRankRankinSelbergIntegral, e] at *
    exact H (fun m => V m * V' m) (fun ξ => Θ ξ * Θ' ξ) β (h.cont.mul h'.cont) (Θ.continuous.mul Θ'.continuous)
      ((SchwartzFourierTransform.schwartz_integrable_addHaar _ Θ).mul_bdd Θ'.continuous.aestronglyMeasurable (.of_forall (Θ'.norm_le_seminorm ℝ))) i hβ
theorem lowerSection_rightTranslate_complex {χ} {f : Fn n} (h : IsLowerBorelSection χ f) (x) : IsLowerBorelSection χ (rt x f) :=
  ⟨h.1.comp (continuous_mul_const x), fun b g hb => by simp only [rt, mul_assoc, h.2 b _ hb]⟩
theorem step (hI : IwasawaMeasureFormula) (hK : KP) {c₀ : ℂ} (h₀ : c₀ ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ ∀ b l μ α, Sm α μ (n + 1) → ∀ f h W W' : Fn n,
    IsLowerBorelSection (chs l μ n) f → IsLowerBorelSection (chs (-l) (-μ) n) h → WhittakerWithSharpGauge b α W → WhittakerWithSharpGauge (!b) α W' →
    (∀ x y, pr (rt y f) (rt x h) = c₀ * bt (rt y W) (rt x W')) → ∀ Φ Φ' : SchwartzMatrixSpace ℂ n (n + 1),
    pr (GodementSection (chC (l n) (μ n)) f Φ) (GodementSection (chC (-l n) (-μ n)) h Φ') =
      c * bt (God b (chC (l n) (μ n)) W Φ) (God (!b) (chC (-l n) (-μ n)) W' Φ') := by
  obtain ⟨c₁, h₁, H₁⟩ := sec (n := n) hI
  obtain ⟨c₂, h₂, H₂⟩ := exists_zetaIntegral_one_eq_mul_integral hI n
  have d := EuclideanFourierIntegrals.d1 (𝕜 := ℂ) (n := n)
  set D : ℂ := (dk ℂ : ℂ) ^ n
  refine ⟨c₁ * c₀ * D * D * c₂⁻¹, by simp [*], fun b l μ α hS f h W W' hf hh hW hW' ih Φ Φ' => ?_⟩
  have u1 := hS.2.2 n (by omega)
  have u2 : |(-μ n).re| ≤ α := by simpa using u1
  have rtW := (whB ℂ n).2.2.2
  have g2 := GaugeTorusIntegral.Wh_God_of_Wh hI (GaugeTorusIntegral.XC_ch_re GindikinKarpelevichCone.cfC (-l n) (-μ n)) u2 hW' Φ'
  have A := godementWhittaker_pairing_eq_integral_fourier hI GindikinKarpelevichCone.cfC (l n) (μ n) hS.1 hS.2.1 u1 hW (wh_comp_em_mul_ab g2) Φ
  have B : ∀ x : Gc n, EqualRankRankinSelbergIntegral 1 (rt x⁻¹ W) (fun m => God (!b) (chC (-l n) (-μ n)) W' Φ' (GodementSections.em m) * ab (dt m) (-(1 / 2)))
      (SchwartzFourierTransform.ftS (!b) (fx Φ x)) = D⁻¹ * ∫ x', lm n (-l n) (-μ n) x' * (c₂ * (c₀⁻¹ * pr (rt x⁻¹ f) (rt x'⁻¹ h)) *
        (D * D⁻¹ * ∫ y, fx Φ x y * fx Φ' x' y)) ∂μG ℂ n := fun x => by
    have w := (rtW _ _ _ hS.1 hW).2 x⁻¹
    have := godementWhittaker_pairing_eq_integral_fourier hI GindikinKarpelevichCone.cfC (-l n) (-μ n) hS.1 hS.2.1 u2 hW' (by rw [Bool.not_not]; exact whittaker_gauge_mul_schwartz_lastRow w (SchwartzFourierTransform.ftS (!b) (fx Φ x))) Φ'
    refine Eq.trans (integral_congr_ae (.of_forall fun m => ?_)) (this.trans (congrArg _ (integral_congr_ae (.of_forall fun x' => ?_))))
    · have : ab (dt m) (1 - 1 / 2) = ab (dt m) (-(1 / 2)) * ab (dt m) 1 := by rw [← EuclideanFourierIntegrals.ab_add (EuclideanFourierIntegrals.glDet_ne_zero _)]; congr 1; ring
      simp only [this]
      exact (by intros; ring : ∀ a b c d e : ℂ, a * (b * c) * d * e = b * (a * d) * (c * e)) _ _ _ _ _
    · beta_reduce
      rw [H₂ b α _ _ (c₀⁻¹ * pr (rt x⁻¹ f) (rt x'⁻¹ h)) hS.1 hS.2.1 w ((rtW _ _ _ hS.1 hW').2 x'⁻¹) fun g => ?_, parseval]
      · rfl
      · have e : ∀ (F : Fn n) a, rt g (rt a F) = rt (g * a) F := fun F a => funext fun z => by simp only [rt, mul_assoc]
        rw [← ((hK n).2.2.2 l μ).2.1 _ _ (lowerSection_rightTranslate_complex hf _) (lowerSection_rightTranslate_complex hh _) g, e, e, e, e, ih, inv_mul_cancel_left₀ h₀]
  have E : bt (God b (chC (l n) (μ n)) W Φ) (God (!b) (chC (-l n) (-μ n)) W' Φ') = _ :=
    Eq.trans (integral_congr_ae (.of_forall fun m => ?_)) A
  · rw [H₁ l μ α hS f h hf hh, E]
    simp only [show GindikinKarpelevichCone.cfC.ch = chC from rfl, B]
    simp only [← integral_const_mul]
    congr 1; funext x; congr 1; funext x'
    simp only [integral_const_mul]
    show _ = _ * (D⁻¹ * (lm n (l n) (μ n) x * _))
    field_simp
  · have : ab (dt m) (-(1 / 2)) * ab (dt m) (1 - 1 / 2) = 1 := by rw [← EuclideanFourierIntegrals.ab_add (EuclideanFourierIntegrals.glDet_ne_zero _), ← EuclideanFourierIntegrals.ab_zero (dt m)]; congr 1; ring
    beta_reduce
    rw [mul_assoc, mul_assoc, this, mul_one]; rfl
theorem trans (b l u) (f W : Fn n) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (x) : ∃ Ψ : SchwartzMatrixSpace ℂ n (n + 1),
    rt x (GodementSection (chC l u) f Φ) = GodementSection (chC l u) f Ψ ∧ rt x (God b (chC l u) W Φ) = God b (chC l u) W Ψ := by
  have m : ∀ a b, chC l u (a * b) = chC l u a * chC l u b := (Loc.complexCharHom l u).map_mul
  refine ⟨(chC l u (dt x) * ab (dt x) (n / 2)) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (SchwartzFiniteDifferences.rM x) Φ, ?_, ?_⟩ <;> funext g <;>
    simp only [rt, GodementSection, God, SchwartzFiniteDifferences.augmentedRows_mul_right, _root_.smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp, smul_eq_mul,
      mul_assoc, integral_const_mul, EuclideanFourierIntegrals.determinant_map_mul, m, EuclideanFourierIntegrals.ab_mul] <;> ring
theorem integrable_wh_em_mul_wh_em (hI : IwasawaMeasureFormula) {b b' α} {V V' : Fn (n + 1)} (h0 : 0 ≤ α) (h1 : α < 1 / 2) (h : WhittakerWithSharpGauge b α V) (h' : WhittakerWithSharpGauge b' α V') :
    Integrable (fun m => V (GodementSections.em m) * V' (GodementSections.em m)) (νS ℂ n) := by
  obtain ⟨N, i, -⟩ := (gauge_integrable_of_iwasawaMeasureFormula hI ℂ n (α + (1 / 2 - α) / 2) (α + (1 / 2 - α) / 2) 1 (by linarith) (by linarith)).1 (by linarith)
  obtain ⟨C, hC⟩ := h.bd ((1 / 2 - α) / 2) (by linarith) N
  obtain ⟨C', hC'⟩ := h'.bd ((1 / 2 - α) / 2) (by linarith) 0
  refine (i.const_mul (C * C')).mono' ((h.cont.mul h'.cont).comp GaugeIntegrability₃.em_cont).aestronglyMeasurable (.of_forall fun m => ?_)
  rw [norm_mul]
  refine (mul_le_mul (hC _) (hC' _) (norm_nonneg _) ((norm_nonneg _).trans (hC _))).trans (le_of_eq ?_)
  rw [SchwartzFiniteDifferences₂.gg_zero_em, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; ring
theorem lin {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {M M' : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup M'] [Module ℂ M'] {s : Set M} {s' : Set M'} (c : ℂ) (p : M →ₗ[ℂ] X → ℂ) (p' : M' →ₗ[ℂ] X → ℂ) (q : M →ₗ[ℂ] Y → ℂ)
    (q' : M' →ₗ[ℂ] Y → ℂ) (hi : ∀ u ∈ Submodule.span ℂ s, ∀ v ∈ Submodule.span ℂ s', Integrable (fun x => p u x * p' v x) μ ∧
      Integrable (fun x => q u x * q' v x) ν) (h : ∀ u ∈ s, ∀ v ∈ s', ∫ x, p u x * p' v x ∂μ = c * ∫ x, q u x * q' v x ∂ν) :
    ∀ u ∈ Submodule.span ℂ s, ∀ v ∈ Submodule.span ℂ s', ∫ x, p u x * p' v x ∂μ = c * ∫ x, q u x * q' v x ∂ν := by
  intro u hu v hv
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem u v a b => exact h u a v b
  | zero_left => simp
  | zero_right => simp
  | add_left u w v a b e h1 h2 =>
    simp only [map_add, Pi.add_apply, add_mul]
    rw [integral_add (hi u a v e).1 (hi w b v e).1, integral_add (hi u a v e).2 (hi w b v e).2, h1, h2, mul_add]
  | add_right u v w a b e h1 h2 =>
    simp only [map_add, Pi.add_apply, mul_add]
    rw [integral_add (hi u a v b).1 (hi u a w e).1, integral_add (hi u a v b).2 (hi u a w e).2, h1, h2, mul_add]
  | smul_left r u v a b h1 => simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, h1]; ring
  | smul_right r u v a b h1 => simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, integral_const_mul, h1]
end MirabolicUnfoldingIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory MirabolicUnfoldingIntegrals
open SymplecticTransfer (rt)
theorem pI (hI : IwasawaMeasureFormula) (hP : PGF) (hK : KP) (hB : SB) : PI := by
  intro n
  induction n with
  | zero =>
    have := isProbabilityMeasure_hm (MaximalCompactGL ℂ 0)
    refine ⟨1, one_ne_zero, fun b l μ α _ u hu v hv x y => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨a', rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp [pr, bt, rt]
  | succ n ih =>
    obtain ⟨c₀, h₀, ih⟩ := ih
    obtain ⟨c, c0, H⟩ := step (n := n) hI hK h₀
    refine ⟨c, c0, fun b l μ α hS u hu v hv x y => ?_⟩
    have n1 : ∀ {m}, Sm α μ m → Sm α (-μ) m := fun h => ⟨h.1, h.2.1, by simpa using h.2.2⟩
    have hS' : Sm α μ n := ⟨hS.1, hS.2.1, fun a h => hS.2.2 a (by omega)⟩
    have rtW := (whB ℂ (n + 1)).2.2.2
    refine lin (μ := hm (MaximalCompactGL ℂ (n + 1))) (ν := νS ℂ n) c (LinearMap.funLeft ℂ ℂ (fun k : MaximalCompactGL ℂ (n + 1) => k.1 * y) ∘ₗ LinearMap.fst ℂ _ _)
      (LinearMap.funLeft ℂ ℂ (fun k : MaximalCompactGL ℂ (n + 1) => k.1 * x) ∘ₗ LinearMap.fst ℂ _ _)
      (LinearMap.funLeft ℂ ℂ (fun h : Gc n => GodementSections.em h * y) ∘ₗ LinearMap.snd ℂ _ _)
      (LinearMap.funLeft ℂ ℂ (fun h : Gc n => GodementSections.em h * x) ∘ₗ LinearMap.snd ℂ _ _) (fun u hu v hv => ?_) ?_ u hu v hv
    · obtain ⟨a1, a2, -⟩ := hB b l μ α _ hS u hu
      obtain ⟨b1, b2, -⟩ := hB _ _ _ α _ (n1 hS) v hv
      have i1 := A.int_K (S := MaximalCompactGL ℂ (n + 1)) (F := fun k => u.1 (k.1 * y) * v.1 (k.1 * x))
        (((lowerSection_rightTranslate_complex a1.1 y).1.mul (lowerSection_rightTranslate_complex b1.1 x).1).comp continuous_subtype_val)
      have i2 := integrable_wh_em_mul_wh_em hI hS.1 hS.2.1 ((rtW _ _ _ hS.1 a2).2 y) ((rtW _ _ _ hS.1 b2).2 x)
      exact ⟨i1, i2⟩
    · rintro _ ⟨u, hu, Φ, hΦ, rfl⟩ _ ⟨v, hv, Φ', hΦ', rfl⟩
      obtain ⟨T, rfl⟩ := ((hP.2 n (n + 1)).1 Φ hΦ).1
      obtain ⟨T', rfl⟩ := ((hP.2 n (n + 1)).1 Φ' hΦ').1
      obtain ⟨a1, a2, -⟩ := hB b l μ α _ hS' u hu
      obtain ⟨b1, b2, -⟩ := hB _ _ _ α _ (n1 hS') v hv
      obtain ⟨Ψ, e1, e2⟩ := trans b (l n) (μ n) u.1 u.2 T y
      obtain ⟨Ψ', e3, e4⟩ := trans (!b) (-l n) (-μ n) v.1 v.2 T' x
      have := H b l μ α hS _ _ _ _ a1.1 b1.1 a2 b2 (ih b l μ α hS' u hu v hv) Ψ Ψ'
      rw [← e1, ← e2, ← e3, ← e4] at this
      exact this
end CyclicBaseChange.I
end
end

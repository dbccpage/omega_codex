import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Convolution.IteratedKernelCommutation

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IteratedConvolutionKernels
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem wt0 (𝕜 : Type) [RCLike 𝕜] (a b : ℤ) : wt 𝕜 (a + b - (b + a)) = 0 := by
  have : a + b - (b + a) = 0 := by ring
  rw [this]; simp [wt]

theorem main : ModulusCharacterKernelRules → FactorKernelDecayContourShift → KernelMellinTransforms → UnitsConvolutionRules → St_kl := by
  intro hch hkd hmel hcv 𝕜 _ _ _ μ hμ
  obtain ⟨c, hc, hm⟩ := hmel 𝕜 μ hμ
  refine ⟨c, hc, ?_⟩
  intro i k₀ h0 L
  have h1 : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IsRapidDecayAtZeroAndInfinity (cvU μ k k') := fun k k' a b => (hcv 𝕜 μ hμ k k' a b).2.1
  have h2 : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → cvU μ k k' = cvU μ k' k := fun k k' a b => (hcv 𝕜 μ hμ k k' a b).2.2.1
  have h3 : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → ∀ x, UnitsMellinTransform μ (cvU μ k k') x = UnitsMellinTransform μ k x * UnitsMellinTransform μ k' x :=
    fun k k' a b => (hcv 𝕜 μ hμ k k' a b).2.2.2.1
  have h4 : ∀ k k' k'' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IsRapidDecayAtZeroAndInfinity k'' → cvU μ (cvU μ k k') k'' = cvU μ k (cvU μ k' k'') :=
    fun k k' k'' a b d => (hcv 𝕜 μ hμ k k' a b).2.2.2.2.2 k'' d
  obtain ⟨-, -, -, -, hadd, -, -, hKD⟩ := hch 𝕜
  have hAL : ∀ x : CharacterEntry, IsRapidDecayAtZeroAndInfinity (fun t : 𝕜ˣ => leftFactorKernel (i + x.1) t / ch x t) := fun x => (hKD _ (hkd 𝕜 (i + x.1)).1).2.1 x
  have hAR : ∀ x : CharacterEntry, IsRapidDecayAtZeroAndInfinity (fun t : 𝕜ˣ => rightFactorKernel (i + x.1) t / ch x t) := fun x => (hKD _ (hkd 𝕜 (i + x.1)).2.1).2.1 x
  have hsh : ∀ (k : 𝕜ˣ → ℂ) (x : CharacterEntry) (s : ℂ), UnitsMellinTransform μ (fun t => k t / ch x t) (i, s) = UnitsMellinTransform μ k (x.1 + i, x.2 + s) := by
    intro k x s
    unfold UnitsMellinTransform
    congr 1; funext t
    rw [div_div, ← hadd]; rfl
  have hEL : ∀ (s : ℂ) (x : CharacterEntry), UnitsMellinTransform μ (fun t : 𝕜ˣ => leftFactorKernel (i + x.1) t / ch x t) (i, s) =
      c * (exp ((s + (x + ((i, 0) : CharacterEntry)).2) ^ 2) * iL 𝕜 ((x + ((i, 0) : CharacterEntry)).1, s + (x + ((i, 0) : CharacterEntry)).2)) := by
    intro s x
    rw [hsh, (hm _ _ _).1, if_pos (wt0 𝕜 _ _)]
    simp [GaussianGammaProductLeft, add_comm]
  have hER : ∀ (s : ℂ) (x : CharacterEntry), UnitsMellinTransform μ (fun t : 𝕜ˣ => rightFactorKernel (i + x.1) t / ch x t) (i, s) =
      c * (exp ((s + (x + ((i, 0) : CharacterEntry)).2) ^ 2) * iR 𝕜 ((x + ((i, 0) : CharacterEntry)).1, s + (x + ((i, 0) : CharacterEntry)).2)) := by
    intro s x
    rw [hsh, (hm _ _ _).2, if_pos (wt0 𝕜 _ _)]
    simp [GaussianGammaProductRight, add_comm]
  simp only [kLl_eq, kRl_eq]
  refine ⟨decayKernel_iteratedKernel h1 _ hAL _ h0 L, decayKernel_iteratedKernel h1 _ hAR _ h0 L, fun s => ⟨?_, ?_⟩, fun L' h => ⟨K_perm h1 h2 h4 _ hAL _ h0 _ _ h,
    K_perm h1 h2 h4 _ hAR _ h0 _ _ h⟩, fun L' => ⟨K_app _ _ _ _, K_app _ _ _ _⟩,
    fun k hk => ⟨iteratedKernel_convolution_comm h1 h2 h4 _ hAL _ h0 k hk L, iteratedKernel_convolution_comm h1 h2 h4 _ hAR _ h0 k hk L⟩⟩
  · rw [Mel_K_eq_pow_mul_prod h1 h3 _ hAL _ h0 (i, s) c _ (hEL s) L]
    simp [GaussianGammaProductLeft, Function.comp_def]
  · rw [Mel_K_eq_pow_mul_prod h1 h3 _ hAR _ h0 (i, s) c _ (hER s) L]
    simp [GaussianGammaProductRight, Function.comp_def]

end GeneralLinearForms.Proofs₂.IteratedConvolutionKernels

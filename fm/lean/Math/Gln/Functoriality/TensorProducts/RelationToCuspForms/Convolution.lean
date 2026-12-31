import Gln.Functoriality.TensorProducts.RelationToCuspForms.Statement
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.LocalConvolution
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (Cc)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem rc_cont {κ W : Fn 𝕜 n} (hκ : Cc κ) (hW : Continuous W) : Continuous (RightConvolution₅ κ W) := by
  have h := continuousOn_integral_of_compact_support (μ := μG 𝕜 n) (s := univ) (k := tsupport κ) hκ.2
    (f := fun g x => κ x * W (g * x)) ((hκ.1.comp continuous_snd).mul (hW.comp (continuous_fst.mul continuous_snd))).continuousOn
    fun g x _ hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  exact continuousOn_univ.1 h
def cv (a κ : Fn 𝕜 n) (z : G 𝕜 n) : ℂ := ∫ x, a x * κ (x⁻¹ * z) ∂μG 𝕜 n
theorem compactlySupported_convolution {a κ : Fn 𝕜 n} (ha : Cc a) (hκ : Cc κ) : Cc (cv a κ) := by
  refine ⟨?_, HasCompactSupport.intro (ha.2.mul hκ.2) fun z hz => ?_⟩
  · have h := continuousOn_integral_of_compact_support (μ := μG 𝕜 n) (s := univ) (k := tsupport a) ha.2
      (f := fun z x => a x * κ (x⁻¹ * z)) ((ha.1.comp continuous_snd).mul (hκ.1.comp
        ((continuous_snd.inv).mul continuous_fst))).continuousOn
      fun z x _ hx => by simp [image_eq_zero_of_notMem_tsupport hx]
    exact continuousOn_univ.1 h
  · refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases h1 : x ∈ tsupport a
    · have h2 : x⁻¹ * z ∉ tsupport κ := fun h => hz ⟨x, h1, x⁻¹ * z, h, by simp⟩
      simp [image_eq_zero_of_notMem_tsupport h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]
theorem rc_rc {a κ W : Fn 𝕜 n} (ha : Cc a) (hκ : Cc κ) (hW : Continuous W) (g : G 𝕜 n) :
    RightConvolution₅ a (RightConvolution₅ κ W) g = RightConvolution₅ (cv a κ) W g := by
  have e1 : ∀ x, RightConvolution₅ κ W (g * x) = ∫ z, κ (x⁻¹ * z) * W (g * z) ∂μG 𝕜 n := fun x => by
    rw [RightConvolution₅, ← integral_mul_left_eq_self (fun z => κ (x⁻¹ * z) * W (g * z)) x]
    simp only [inv_mul_cancel_left, mul_assoc]
  have F : Integrable (Function.uncurry fun x z => a x * (κ (x⁻¹ * z) * W (g * z))) ((μG 𝕜 n).prod (μG 𝕜 n)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro (ha.2.prod (ha.2.mul hκ.2)) fun p hp => ?_)
    · exact (ha.1.comp continuous_fst).mul ((hκ.1.comp (continuous_fst.inv.mul continuous_snd)).mul
        (hW.comp (continuous_const.mul continuous_snd)))
    · simp only [Function.uncurry]
      by_cases h1 : p.1 ∈ tsupport a
      · have h2 : p.1⁻¹ * p.2 ∉ tsupport κ := fun h => hp ⟨h1, p.1, h1, p.1⁻¹ * p.2, h, by simp⟩
        simp [image_eq_zero_of_notMem_tsupport h2]
      · simp [image_eq_zero_of_notMem_tsupport h1]
  show ∫ x, a x * RightConvolution₅ κ W (g * x) ∂μG 𝕜 n = _
  simp only [e1, ← integral_const_mul]
  rw [integral_integral_swap F]
  show _ = ∫ z, (∫ x, a x * κ (x⁻¹ * z) ∂μG 𝕜 n) * W (g * z) ∂μG 𝕜 n
  simp only [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => integral_congr_ae (.of_forall fun x => ?_))
  ring
end FontaineMazurTheory.Z.LocalConvolution
namespace FontaineMazurTheory.Z
theorem localConvolutionProperties_holds : LocalConvolutionProperties := fun 𝕜 _ n κ hκ => ⟨fun W hW => LocalConvolution.rc_cont hκ hW, fun a ha =>
  ⟨LocalConvolution.cv a κ, LocalConvolution.compactlySupported_convolution ha hκ, fun W hW => funext (LocalConvolution.rc_rc ha hκ hW)⟩⟩
end FontaineMazurTheory.Z

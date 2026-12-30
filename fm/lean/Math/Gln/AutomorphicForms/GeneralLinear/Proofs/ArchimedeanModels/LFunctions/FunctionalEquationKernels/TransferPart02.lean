import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.Coefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.CuspFormConvolution.InnerProduct

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelTransferPartTwo
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜} {ι : Type} [Fintype ι]

theorem groupIntegral_zero {n : ℕ} : GeneralLinearIntegral μ (fun _ : GL (Fin n) 𝕜 => (0 : ℂ)) = 0 := by
  simp [GeneralLinearIntegral, ex0]

theorem step {n : ℕ} [IsFiniteMeasure (mu0 k n)] (hμ : μ.IsAddHaarMeasure) (A : UniformInfinitePlaces k 𝕜 ι) (j : ι) (B : GL (Fin n) 𝕜 → ℂ) (hB : IsRapidlyIntegrableKernel μ B)
    (c c' V : AdelicBoundedContinuous k n) (hc' : (c' : G k n → ℂ) = cJ μ A j B c) (hQ : ∀ g', ip (fun h => c (h * g')) V = 0) (g' : G k n) :
    ip (fun h => c' (h * g')) V = 0 := by
  have := hμ
  have h := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.swapI μ B hB.1 (by simpa using hB.2 0) c V (fun x => g' * jA A j x)
    (continuous_const.mul (GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A j))
  have e : (fun h => c' (h * g')) = fun h => GeneralLinearIntegral μ (fun x => B x * c (h * (g' * jA A j x))) := by
    funext h; rw [hc']; simp only [cJ, mul_assoc]
  rw [e]; unfold ip
  rw [← h]
  simp only [hQ, mul_zero, groupIntegral_zero]

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.ClassInnerProductProperties → ClassAdmissibility.ClassRightTranslate → KernelOperatorPreservesInvariantSpace → KernelOperatorPreservesClass → AdjointKernelIntegrable → KernelOperatorAdjointOnClass → AnnihilationOfSmoothedTranslates := by
  intro slz ipT clX cjU _ kms _ k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 i F β v₁ p hμ hU hF hβ hv₁ hk hp hyp x g
  have : IsFiniteMeasure (mu0 k f.n) := (slz k f.n f.pos).1
  have hcj := cjU k 𝕜 μ ι A f M 𝒰 hμ hU
  have hFs := kms 𝕜 μ f.n F hμ hF
  have hss : (fun x => conj ((fun x => conj (F x⁻¹)) x⁻¹)) = F := by funext x; simp
  have hp' : RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) p ∈ 𝒰 := (hU.2 p hp).2.2.2 x
  obtain ⟨⟨q, hq, hqe⟩, -⟩ := hcj i F hF _ hp'
  rw [← hqe]
  rcases (hU.2 q hq).1 with h0 | hclq
  · simp [h0]
  exfalso
  obtain ⟨⟨b₁, hb₁, hb₁e⟩, hadj⟩ := hcj i _ hFs q hq
  rw [hss] at hadj
  rcases (hU.2 p hp).1 with hp0 | hclp
  · obtain ⟨h, -⟩ := hclq
    apply h.ne
    rw [hqe]; funext g
    simp [hp0, cJ, groupIntegral_zero]
  have hclp' : InCuspidalClass f (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) p) := clX k f p (jE x) hclp
  have e1 : ip (q : G k f.n → ℂ) q = ip (b₁ : G k f.n → ℂ) (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) p) := by
    have := hadj _ hclp'
    rw [← hb₁e, ← hqe] at this; exact this.symm
  rcases (hU.2 b₁ hb₁).1 with hb0 | hclb
  · exact (ipT k f q q hclq hclq).2.2 (by rw [e1, hb0]; simp [ip])
  have hb₂ : RankinSelbergDefinitions.RightTranslationOperator₂ (jE x⁻¹) b₁ ∈ 𝒰 := (hU.2 b₁ hb₁).2.2.2 x⁻¹
  have e2 : ip (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x⁻¹) b₁ : G k f.n → ℂ) p = ip (b₁ : G k f.n → ℂ) (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) p) := by
    have := (ipT k f b₁ p hclb hclp).2.1 (jE x⁻¹)
    rw [map_inv, inv_inv] at this; rw [map_inv]; exact this
  obtain ⟨hcv, -⟩ := id hv₁
  obtain ⟨C, hC⟩ := hcv.bdd
  let V : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup v₁ hcv.cont C hC
  have hQ : ∀ g', ip (fun h => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x⁻¹) b₁ (h * g')) V = 0 := by
    intro g'
    have h1 := (ipT k f b₁ v₁ hclb hv₁).2.1 (g' * jE x⁻¹)
    have h2 := hadj _ (clX k f v₁ (g' * jE x⁻¹)⁻¹ hv₁)
    have h3 : (fun h => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x⁻¹) b₁ (h * g')) = fun h => b₁ (h * (g' * jE x⁻¹)) := by
      funext h; rw [← mul_assoc]; rfl
    have h4 : cJ μ A i F (fun g => v₁ (g * (g' * jE x⁻¹)⁻¹)) = fun _ => 0 := funext (hk _)
    show ip _ v₁ = 0
    rw [h3, h1, hb₁e, h2, h4]; simp [ip]
  have hl : ∀ l : List ι, ∃ c ∈ 𝒰, (c : G k f.n → ℂ) = l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x⁻¹) b₁) ∧
      ∀ g', ip (fun h => c (h * g')) V = 0 := by
    intro l
    induction l with
    | nil => exact ⟨_, hb₂, rfl, hQ⟩
    | cons j l ih =>
      obtain ⟨c, hc, hce, hcQ⟩ := ih
      have hkm := GeneralLinearForms.Proofs₂.CuspFormJointEigenvectors.km hμ (hβ j)
      obtain ⟨⟨c', hc', hc'e⟩, -⟩ := hcj j _ hkm c hc
      exact ⟨c', hc', by rw [hc'e, hce]; rfl, step hμ A j _ hkm c c' V hc'e hcQ⟩
  obtain ⟨c, hc, hce, hcQ⟩ := hl Finset.univ.toList
  have h3 : ip (archKernelOperatorProd μ A β (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x⁻¹) b₁)) v₁ = 0 := by
    have := hcQ 1
    simp only [mul_one] at this
    rw [show archKernelOperatorProd μ A β (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x⁻¹) b₁) = c from hce.symm]; exact this
  exact (ipT k f q q hclq hclq).2.2 (by rw [e1, ← e2, ← hyp _ hb₂, h3])

end GeneralLinearForms.Proofs₂.KernelTransferPartTwo

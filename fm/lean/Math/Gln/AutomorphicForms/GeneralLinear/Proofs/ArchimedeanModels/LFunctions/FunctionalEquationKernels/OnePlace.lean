import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.TranslateSpan
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (bd continuous_place_embedding swapI)
open GeneralLinearForms.Proofs₂.RealCapelliEigenvalues (archProjection_archEmbedding comm_of groupIntegral_const_mul_left)
open GeneralLinearForms.Proofs₂.AdmissibilityTransfer (ginf_jE_eq_self placeProjection_placeInclusion)

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]
variable {f : Form k} {M : (Ad k)ˣ} {𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)} {φ : AdelicBoundedContinuous k f.n}

theorem cl_tr (hCS : IsClosedInvariantFormSpace f M 𝒰) (hφ : φ ∈ 𝒰) (h0 : φ ≠ 0) (y : GL (Fin f.n) (EE k)) : InCuspidalClass f (RightTranslationOperator₂ (jE y) φ) := by
  refine ((hCS.2 _ ((hCS.2 φ hφ).2.2.2 y)).1).resolve_left fun h => h0 ?_
  ext g
  have := congrArg (fun b : AdelicBoundedContinuous k f.n => b (g * (jE y)⁻¹)) h
  simpa [RankinSelbergDefinitions.RightTranslationOperator₂] using this

theorem YY_le_of_mem (hCS : IsClosedInvariantFormSpace f M 𝒰) (hφ : φ ∈ 𝒰) : ClosedTranslateSpan φ ≤ 𝒰 :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by rintro _ ⟨y, rfl⟩; exact (hCS.2 φ hφ).2.2.2 y)) hCS.1

theorem coef (hipT : ClassAdmissibility.ClassInnerProductProperties) (A : UniformInfinitePlaces k 𝕜 ι) (hCS : IsClosedInvariantFormSpace f M 𝒰) (hφ : φ ∈ 𝒰) (h0 : φ ≠ 0) (i : ι) (ϰ : GL (Fin f.n) (EE k) → ℂ)
    (hϰ : ∀ y, A.gI i y = 1 → ∀ x x' : GL (Fin f.n) 𝕜, ip (fun g => φ (g * jA A i x * jE y)) (fun g => φ (g * jA A i x')) = ϰ y * ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i x'))
    (x : GL (Fin f.n) 𝕜) (y : GL (Fin f.n) (EE k)) :
    ip (fun g => φ (g * jA A i x)) (RightTranslationOperator₂ (jE y) φ) =
      ϰ ((A.infinitePlaceEmbedding₃ i (A.gI i y))⁻¹ * y)⁻¹ * ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i (A.gI i y)) := by
  set x' := A.gI i y with hx'
  set y' := (A.infinitePlaceEmbedding₃ i x')⁻¹ * y with hy'
  have g1 : A.gI i y' = 1 := by rw [hy', map_mul, map_inv, placeProjection_placeInclusion, hx', inv_mul_cancel]
  have g2 : A.gI i y'⁻¹ = 1 := by rw [map_inv, g1, inv_one]
  have cm : ∀ z, (jE y' : G k f.n) * jA A i z = jA A i z * jE y' :=
    comm_of A i _ (by show A.gI i (glInfiniteComponent (jE y' : G k f.n)) = 1; rw [ginf_jE_eq_self, g1])
  have cm' : ∀ z, (jE y'⁻¹ : G k f.n) * jA A i z = jA A i z * jE y'⁻¹ :=
    comm_of A i _ (by show A.gI i (glInfiniteComponent (jE y'⁻¹ : G k f.n)) = 1; rw [ginf_jE_eq_self, g2])
  have ey : (jE y : G k f.n) = jA A i x' * jE y' := by
    show _ = jE (A.infinitePlaceEmbedding₃ i x') * jE y'
    rw [← map_mul, hy', mul_inv_cancel_left]
  have T : ip (fun g => φ (g * jE y'⁻¹ * jA A i x)) (fun g => φ (g * jA A i x')) =
      ip (fun g => φ (g * jA A i x)) (fun g => φ (g * (jE y'⁻¹ : G k f.n)⁻¹ * jA A i x')) :=
    (hipT k f _ _ (cl_tr hCS hφ h0 (A.infinitePlaceEmbedding₃ i x)) (cl_tr hCS hφ h0 (A.infinitePlaceEmbedding₃ i x'))).2.1 (jE y'⁻¹)
  rw [← hϰ y'⁻¹ g2 x x']
  have e1 : (fun g => φ (g * jA A i x * jE y'⁻¹)) = fun g => φ (g * jE y'⁻¹ * jA A i x) := by
    funext g; rw [mul_assoc, ← cm', ← mul_assoc]
  have e2 : ((RightTranslationOperator₂ (jE y) φ : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = fun g => φ (g * (jE y'⁻¹ : G k f.n)⁻¹ * jA A i x') := by
    funext g
    show φ (g * jE y) = _
    rw [map_inv, inv_inv, ey, mul_assoc g, cm]
  rw [e1, e2, T]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → ArchimedeanWhittakerIntegrals.MellinEntireBoundedInStrips → ArchimedeanWhittakerIntegrals.WeakEquationOfEntire → ArchimedeanWhittakerIntegrals.St_gi → KernelsHeckeCharacters.St_sa2 → ClassAdmissibility.ClassInnerProductProperties → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelOperatorPreservesInvariantSpace → KernelOperatorStatement → ExistsRadialKernelOfMellin → LocalEquationFromGlobalQuotient → LocalEquationFromGlobalKernels := by
  intro _ hfm _ hM hgi _ hipT hslz hcjU hfk hkin hpl k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 i φ ϰ M₀ T a hSD hEx hPar hMd hSat hCS hφ h0 hϰ
  have := (hslz k f.n f.pos).1
  have := hSD.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨D, N, σ, hD, hN, hI⟩ := hpl k 𝕜 μ ι A f M 𝒰 i φ ϰ M₀ T a hSD hEx hPar hMd hSat hCS hφ h0 hϰ
  have hCl : InCuspidalClass f φ := (hCS.2 φ hφ).1.resolve_left h0
  have hw : ∀ x' : GL (Fin f.n) 𝕜, Continuous fun x : GL (Fin f.n) 𝕜 => ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i x') :=
    fun x' => continuous_innerProduct_translate φ (RightTranslationOperator₂ (jA A i x') φ) (jA A i) (continuous_place_embedding A i)
  have hC : ∀ x' x : GL (Fin f.n) 𝕜, ‖ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i x')‖ ≤ ‖φ‖ * ‖φ‖ * (mu0 k f.n).real Set.univ :=
    fun x' x => norm_integral_le_of_norm_le_const (Eventually.of_forall fun g => bd φ φ _ _)
  obtain ⟨kL, kR, dL, dR, nL, nR, hFE⟩ := local_pair hfm hM hgi hkin μ hSD
    (fun x' x => ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i x')) hw _ hC
    (by simpa only [map_one, mul_one] using (hipT k f φ φ hCl hCl).2.2) D N σ hD hN hI
  refine ⟨kL, kR, dL, dR, nL, nR, ?_⟩
  obtain ⟨hKM, hiff⟩ := hfk k 𝕜 μ ι A f.n i kL kR hSD dL dR
  refine (hiff φ φ.continuous ⟨‖φ‖, φ.norm_coe_le_norm⟩).2 fun a' Ψ g => ?_
  have hCSY : IsClosedInvariantFormSpace f M (ClosedTranslateSpan φ) := ⟨Submodule.isClosed_topologicalClosure _, fun v hv =>
    ⟨(hCS.2 v (YY_le_of_mem hCS hφ hv)).1, (hCS.2 v (YY_le_of_mem hCS hφ hv)).2.1, (hCS.2 v (YY_le_of_mem hCS hφ hv)).2.2.1, fun x => Rt_jE_mem_YY φ x v hv⟩⟩
  obtain ⟨⟨v', hv', ev⟩, -⟩ := hcjU k 𝕜 μ ι A f M (ClosedTranslateSpan φ) hSD.1 hCSY i _ (hKM a' Ψ) φ (self_mem_closedTranslateSpan φ)
  have hF0 : IGc μ (FunctionalEquationKernelDifference μ kL kR a' Ψ) := by simpa using (hKM a' Ψ).2 0
  have ho : ∀ y : GL (Fin f.n) (EE k), ip v' (RightTranslationOperator₂ (jE y) φ) = 0 := by
    intro y
    have s := swapI μ _ (hKM a' Ψ).1 hF0 φ (RightTranslationOperator₂ (jE y) φ) (jA A i) (continuous_place_embedding A i)
    have e : ip v' (RightTranslationOperator₂ (jE y) φ) = ∫ h, GeneralLinearIntegral μ (fun x => FunctionalEquationKernelDifference μ kL kR a' Ψ x * φ (h * jA A i x)) * conj ((RightTranslationOperator₂ (jE y) φ) h) ∂mu0 k f.n := by
      unfold ip; rw [ev]; rfl
    rw [e, ← s]
    simp only [coef hipT A hCS hφ h0 i ϰ hϰ]
    have e3 : (fun x => FunctionalEquationKernelDifference μ kL kR a' Ψ x * (ϰ ((A.infinitePlaceEmbedding₃ i (A.gI i y))⁻¹ * y)⁻¹ * ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i (A.gI i y)))) =
        fun x => ϰ ((A.infinitePlaceEmbedding₃ i (A.gI i y))⁻¹ * y)⁻¹ * (FunctionalEquationKernelDifference μ kL kR a' Ψ x * ip (fun g => φ (g * jA A i x)) fun g => φ (g * jA A i (A.gI i y))) := by
      funext x; ring
    rw [e3, groupIntegral_const_mul_left, groupIntegral_equationKernel_mul_eq_zero hfk μ hSD A i kL kR dL dR _ (hw _) _ (hC _) (hFE _) a' Ψ, mul_zero]
  have hz := ip_eq_zero_of_mem_YY φ v' ho v' hv'
  rcases (hCSY.2 v' hv').1 with h | h
  · rw [← ev, h]; rfl
  · exact absurd hz (hipT k f v' v' h h).2.2

end GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas

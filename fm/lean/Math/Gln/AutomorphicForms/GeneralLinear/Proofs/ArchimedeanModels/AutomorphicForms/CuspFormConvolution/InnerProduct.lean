import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ApproximateUnits
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.CuspFormConvolution.CommutingOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.SymmetricOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.SpectralTheory.L1Bound

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspFormJointEigenvectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜} {ι : Type} [Fintype ι]
  {A : UniformInfinitePlaces k 𝕜 ι} {f : Form k} {M : (Ad k)ˣ} {𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)}

theorem km (hμ : μ.IsAddHaarMeasure) {n : ℕ} {β : Mx n 𝕜 → ℝ} (hβ : IsSymmetricBumpKernel β) : IsRapidlyIntegrableKernel μ fun x : GL (Fin n) 𝕜 => (β x.val : ℂ) :=
  GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.admissibleKernel_of_compactSupport_matrix μ hβ.1

theorem exB (hU : KernelOperatorPreservesInvariantSpace) (hN : BumpOperatorLinear) (hμ : μ.IsAddHaarMeasure) (hcs : IsClosedInvariantFormSpace f M 𝒰) (i : ι) (β : Mx f.n 𝕜 → ℝ) (hβ : IsSymmetricBumpKernel β) :
    ∃ B : Module.End ℂ 𝒰, ∀ φ : 𝒰, ⇑(B φ).1 = cJ μ A i (fun x => (β x.val : ℂ)) φ.1 := by
  have ex : ∀ φ : 𝒰, ∃ ψ : 𝒰, ⇑ψ.1 = cJ μ A i (fun x => (β x.val : ℂ)) φ.1 := fun φ => by
    obtain ⟨ψ, e1, e2⟩ := (hU k 𝕜 μ ι A f M 𝒰 hμ hcs i _ (km hμ hβ) φ.1 φ.2).1
    exact ⟨⟨ψ, e1⟩, e2⟩
  choose Af hAf using ex
  have key : ∀ (c : ℂ) (x y : 𝒰), Af (c • x + y) = c • Af x + Af y := fun c x y =>
    Subtype.ext (DFunLike.coe_injective (by
      rw [hAf]
      have := hN k 𝕜 μ ι A f.n i β hμ hβ c x.1 y.1
      show cJ μ A i (fun x => (β x.val : ℂ)) ((c • x.1 + y.1 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = c • ⇑(Af x).1 + ⇑(Af y).1
      rw [this, hAf, hAf]))
  have z : Af 0 = 0 := by
    have := key (-1) 0 0
    simpa using this
  refine ⟨{ toFun := Af, map_add' := fun x y => by simpa using key 1 x y,
            map_smul' := fun c x => by simpa [z] using key c x 0 }, hAf⟩

theorem integral_convolution_mul_conj_symm (hU : KernelOperatorPreservesInvariantSpace) (hμ : μ.IsAddHaarMeasure) (hcs : IsClosedInvariantFormSpace f M 𝒰) (i : ι) (β : Mx f.n 𝕜 → ℝ) (hβ : IsSymmetricBumpKernel β)
    (B : Module.End ℂ 𝒰) (hB : ∀ φ : 𝒰, ⇑(B φ).1 = cJ μ A i (fun x => (β x.val : ℂ)) φ.1) (φ ψ : 𝒰) :
    ∫ x, (B φ).1 x * conj (ψ.1 x) ∂mu0 k f.n = ∫ x, φ.1 x * conj ((B ψ).1 x) ∂mu0 k f.n := by
  rcases (hcs.2 ψ.1 ψ.2).1 with h | h
  · have : ψ = 0 := Subtype.ext h
    subst this
    simp
  · have := (hU k 𝕜 μ ι A f M 𝒰 hμ hcs i _ (km hμ hβ) φ.1 φ.2).2 ψ.1 h
    have e : (fun x : GL (Fin f.n) 𝕜 => conj ((β x⁻¹.val : ℝ) : ℂ)) = fun x => ((β x.val : ℝ) : ℂ) := by
      funext x; rw [hβ.2.2.2.2 x, conj_ofReal]
    rw [e] at this
    simp only [hB]
    exact this

def bf [IsFiniteMeasure (mu0 k f.n)] (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) : 𝒰 →ₗ[ℂ] 𝒰 →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun φ ψ : 𝒰 => GeneralLinearForms.Proofs₂.SymmetricOperatorParseval.ip (mu0 k f.n) φ.1 ψ.1)
    (fun _ _ _ => GeneralLinearForms.Proofs₂.SymmetricOperatorParseval.boundedInner_add_left _ _ _ _) (fun _ _ _ => GeneralLinearForms.Proofs₂.SymmetricOperatorParseval.boundedInner_smul_left _ _ _ _)
    (fun _ _ _ => GeneralLinearForms.Proofs₂.SymmetricOperatorParseval.boundedInner_add_right _ _ _ _) (fun _ _ _ => GeneralLinearForms.Proofs₂.SymmetricOperatorParseval.boundedInner_smul_right _ _ _ _)

theorem innerProductForm_apply [IsFiniteMeasure (mu0 k f.n)] (φ ψ : 𝒰) : bf 𝒰 φ ψ = ∫ x, φ.1 x * conj (ψ.1 x) ∂mu0 k f.n := rfl

end GeneralLinearForms.Proofs₂.CuspFormJointEigenvectors

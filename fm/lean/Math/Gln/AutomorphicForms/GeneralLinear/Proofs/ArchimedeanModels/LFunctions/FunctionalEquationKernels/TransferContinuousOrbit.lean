import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.TranslateSpan
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.OrthogonalComplement.InnerProductFunctional
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.UnitarySupNorm

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionVanishingTransfer
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas (integrable_mul_conj_boundedContinuous)
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (bd)
open GeneralLinearForms.Proofs₂.RealCapelliEigenvalues (admissibleKernel_of_compactSupport_matrix)

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ι : Type} [Fintype ι]
variable {f : Form k} {M : (Ad k)ˣ} {𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)}

theorem exists_mem_eq_archKernelOperatorProd (hcjU : KernelOperatorPreservesInvariantSpace) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (A : UniformInfinitePlaces k 𝕜 ι) (hCS : IsClosedInvariantFormSpace f M 𝒰) (β : ι → Mx f.n 𝕜 → ℝ) (hβ : ∀ i, IsSymmetricBumpKernel (β i)) :
    ∀ b ∈ 𝒰, ∃ b' ∈ 𝒰, (b' : G k f.n → ℂ) = archKernelOperatorProd μ A β b := by
  intro b hb
  unfold archKernelOperatorProd
  induction (Finset.univ : Finset ι).toList with
  | nil => exact ⟨b, hb, rfl⟩
  | cons i l ih =>
    obtain ⟨b₁, h₁, e₁⟩ := ih
    obtain ⟨⟨b₂, h₂, e₂⟩, -⟩ := hcjU k 𝕜 μ ι A f M 𝒰 hμ hCS i _ (admissibleKernel_of_compactSupport_matrix μ (hβ i).1) b₁ h₁
    exact ⟨b₂, h₂, by rw [e₂, e₁]; rfl⟩

theorem innerProduct_eq_conj {n : ℕ} (a b : G k n → ℂ) : ip a b = conj (ip b a) := by
  unfold ip
  rw [← integral_conj]
  congr 1; funext g; simp [mul_comm]

def lv {n : ℕ} [IsFiniteMeasure (mu0 k n)] (v : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ where
  toFun b := ip b v
  map_add' b b' := by
    unfold ip
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, add_mul]
    exact integral_add (integrable_mul_conj_boundedContinuous b v) (integrable_mul_conj_boundedContinuous b' v)
  map_smul' c b := by
    unfold ip
    simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul _ _

def cf (n : ℕ) : AdelicBoundedContinuous k n →ₗ[ℂ] (G k n → ℂ) where
  toFun b := b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem uc (hslz : ConverseTheoremPreliminaries.SliceMeasureIntegration) (hno : ClassAdmissibility.St_no) (hclX : ClassAdmissibility.ClassRightTranslate) (hoc : ClosedInvariantSpaceEqOfOrthogonal) (hcsV : LeastClosedInvariantSpaceExists) (hcjU : KernelOperatorPreservesInvariantSpace) (hrz : BumpProductRieszRepresentation) (hapx : ArchimedeanModels.KernelUniformApproximation)
    (htrA : AnnihilatedVectorsClosedInvariant) (htrB : AnnihilationOfSmoothedTranslates) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (F : GL (Fin f.n) 𝕜 → ℂ) (hKM : IsRapidlyIntegrableKernel μ F)
    (v₀ : G k f.n → ℂ) (hv₀ : InCuspidalClass f v₀) (hkill : ∀ g' g, cJ μ A i F (fun y => v₀ (y * g')) g = 0)
    (v : AdelicBoundedContinuous k f.n) (hCl : InCuspidalClass f v) (hLev : Lev Set.univ M v) (hcont : Continuous fun x : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE x) v) (g : G k f.n) :
    cJ μ A i F v g = 0 := by
  have := (hslz k f.n f.pos).1
  obtain ⟨𝒰, hCS, hv, -⟩ := hcsV k f M v hCl hLev hcont
  obtain ⟨𝒰₀, hCS₀, hmem⟩ := htrA k 𝕜 μ ι A f M 𝒰 i F hμ hCS hKM
  have hle : 𝒰₀ ≤ 𝒰 := fun w hw => ((hmem w).1 hw).1
  have heq : 𝒰₀ = 𝒰 := by
    refine hoc k f M 𝒰 𝒰₀ hCS hCS₀ hle fun w hw horth => by_contra fun hw0 => ?_
    have hwCl : InCuspidalClass f w := (hCS.2 w hw).1.resolve_left hw0
    obtain ⟨x, hx⟩ := hno k f v₀ w hv₀ hwCl
    have hv₁ := hclX k f v₀ x hv₀
    obtain ⟨hcf, -⟩ := id hv₁
    obtain ⟨C₁, hC₁⟩ := hcf.bdd
    set v₁ : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => v₀ (g * x)) hcf.cont C₁ hC₁ with hv₁d
    have hx' : ip (w : G k f.n → ℂ) v₁ ≠ 0 := by
      rw [innerProduct_eq_conj]; exact (map_ne_zero _).2 hx
    set vol := (mu0 k f.n).real Set.univ with hvol
    have vol_ne_zero₃ : 0 ≤ vol := measureReal_nonneg
    have hδ : 0 < ‖ip (w : G k f.n → ℂ) v₁‖ := norm_pos_iff.2 hx'
    have hden : 0 < 2 * (‖v₁‖ * vol + 1) := by positivity
    obtain ⟨β, hβ, hap⟩ := hapx k 𝕜 μ ι A f M 𝒰 hμ hCS w hw (‖ip (w : G k f.n → ℂ) v₁‖ / (2 * (‖v₁‖ * vol + 1))) (div_pos hδ hden)
    obtain ⟨Tw, hTw, eTw⟩ := exists_mem_eq_archKernelOperatorProd hcjU μ hμ A hCS β hβ w hw
    have hne : ip (Tw : G k f.n → ℂ) v₁ ≠ 0 := by
      intro h0
      have e : ip (Tw : G k f.n → ℂ) v₁ - ip (w : G k f.n → ℂ) v₁ = ∫ g, (Tw g - w g) * conj (v₁ g) ∂mu0 k f.n := by
        unfold ip
        rw [← integral_sub (integrable_mul_conj_boundedContinuous Tw v₁) (integrable_mul_conj_boundedContinuous w v₁)]
        congr 1; funext g; ring
      have b1 : ‖∫ g, (Tw g - w g) * conj (v₁ g) ∂mu0 k f.n‖ ≤ (‖ip (w : G k f.n → ℂ) v₁‖ / (2 * (‖v₁‖ * vol + 1)) * ‖v₁‖) * vol := by
        refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun g => ?_)
        rw [norm_mul, RCLike.norm_conj]
        refine mul_le_mul ?_ (v₁.norm_coe_le_norm g) (norm_nonneg _) (div_pos hδ hden).le
        rw [eTw]; exact hap g
      rw [← e, h0, zero_sub, norm_neg] at b1
      have : ‖ip (w : G k f.n → ℂ) v₁‖ / (2 * (‖v₁‖ * vol + 1)) * ‖v₁‖ * vol = ‖ip (w : G k f.n → ℂ) v₁‖ * ((‖v₁‖ * vol) / (2 * (‖v₁‖ * vol + 1))) := by ring
      rw [this] at b1
      have h2 : (‖v₁‖ * vol) / (2 * (‖v₁‖ * vol + 1)) < 1 := by
        rw [div_lt_one hden]
        have : 0 ≤ ‖v₁‖ * vol := by positivity
        linarith
      nlinarith
    obtain ⟨Λ, hΛ⟩ := GeneralLinearForms.Proofs₂.InducedPairingRepresentingVector.ext_fun (cf (k := k) f.n) DFunLike.coe_injective (lv v₁)
    obtain ⟨p, hp, hpe⟩ := hrz k 𝕜 μ ι A f M 𝒰 hμ hCS β hβ 𝒰 le_rfl hCS.1 (exists_mem_eq_archKernelOperatorProd hcjU μ hμ A hCS β hβ) Λ
      ⟨n2 (v₁ : G k f.n → ℂ), fun b _ => by
        have := hΛ b
        rw [show Λ (b : G k f.n → ℂ) = lv v₁ b from this]
        exact GeneralLinearForms.Proofs₂.InnerProductFunctional.cs b v₁⟩
    have hT : ∀ b ∈ 𝒰, ip (archKernelOperatorProd μ A β b) (fun g => v₀ (g * x)) = ip (b : G k f.n → ℂ) p := by
      intro b hb
      obtain ⟨b', _, e'⟩ := exists_mem_eq_archKernelOperatorProd hcjU μ hμ A hCS β hβ b hb
      rw [← hpe b hb, ← e']
      exact (hΛ b').symm
    have hp0 : p ∈ 𝒰₀ := (hmem p).2 ⟨hp, htrB k 𝕜 μ ι A f M 𝒰 i F β _ p hμ hCS hKM hβ hv₁
      (fun g' g => by simpa only [mul_assoc] using hkill (g' * x) g) hp hT⟩
    have h3 := hT w hw
    rw [horth p hp0, ← eTw] at h3
    exact hne h3
  have h := ((hmem v).1 (heq ▸ hv)).2 1 g
  have e : RightTranslationOperator₂ (jE (1 : GL (Fin f.n) (EE k))) v = v := by ext y; simp [RankinSelbergDefinitions.RightTranslationOperator₂]
  rwa [e] at h

end GeneralLinearForms.Proofs₂.ConvolutionVanishingTransfer

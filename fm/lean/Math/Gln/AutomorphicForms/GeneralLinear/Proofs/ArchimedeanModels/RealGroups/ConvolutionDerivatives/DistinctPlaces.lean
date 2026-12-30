import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionDerivatives.KernelBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.DerivativeStability
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries (V U uv vl ex ex_deriv ex_zero U_open mem_U mulL mulL_apply)
open GeneralLinearForms.Proofs₂.SmoothDerivativeStability (RealBasisMatrix₂)

theorem ex_neg {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : ex (-X) t * ex X t = 1 := by
  have e : ex (-X) t = ex X (-t) := by
    apply Units.ext
    simp only [ex, IsUnit.unit_spec]
    congr 1
    push_cast
    rw [smul_neg, neg_smul]
  rw [e, ← ex_add, neg_add_cancel, ex_zero]

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure]
variable {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) {f : Form k} {M : (Ad k)ˣ} {𝒰 𝒱 : Submodule ℂ (AdelicBoundedContinuous k f.n)} (hCS : IsClosedInvariantFormSpace f M 𝒰) (h𝒱 : ∀ v, v ∈ 𝒱 ↔ v ∈ 𝒰 ∧ IsSmoothVector₃ v)

include hCS h𝒱 in
theorem fieldSame (higi : ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant) (i : ι) (X : Matrix (Fin f.n) (Fin f.n) 𝕜) {F : GL (Fin f.n) 𝕜 → ℂ} (hF : CKp 1 F) {u : AdelicBoundedContinuous k f.n} (hu : u ∈ 𝒱) (g : G k f.n) :
    lie (jA A i) X (cJ μ A i F u) g = cJ μ A i (LF (-X) F) u g := by
  have hc : Continuous fun x : GL (Fin f.n) 𝕜 => u (g * jA A i x) := RealCapelliEigenvalues.cont_1 A hCS ((h𝒱 u).1 hu).1 i g
  have h := (loc_der μ (-X) hF hc).deriv
  unfold cJ
  rw [← h]
  show deriv (fun t : ℝ => GeneralLinearIntegral μ fun x => F x * u (g * jA A i (ex X t) * jA A i x)) 0 = _
  congr 1
  funext t
  rw [← (higi 𝕜 μ hμ f.n (fun x => F (ex (-X) t * x) * u (g * jA A i x)) (ex X t)).1]
  congr 1
  funext x
  rw [← mul_assoc (ex (-X) t), ex_neg, one_mul, map_mul (jA A i), ← mul_assoc g]

theorem coe_Ri_eq_comp_mul_jA (b : ι) (x : GL (Fin f.n) 𝕜) (u : AdelicBoundedContinuous k f.n) : (RepresentationAtInfinitePlace A b x u : G k f.n → ℂ) = fun h => u (h * jA A b x) := rfl

theorem lie_placeTranslate_apply {b i : ι} (hb : b ≠ i) (X : Matrix (Fin f.n) (Fin f.n) 𝕜) (x : GL (Fin f.n) 𝕜) (u : AdelicBoundedContinuous k f.n) (g : G k f.n) :
    lie (jA A i) X (RepresentationAtInfinitePlace A b x u : G k f.n → ℂ) g = lie (jA A i) X u (g * jA A b x) := by
  rw [coe_Ri_eq_comp_mul_jA]
  unfold lie
  congr 1
  funext t
  show u (g * jA A i _ * jA A b x) = u (g * jA A b x * jA A i _)
  rw [mul_assoc, mul_assoc, RealCapelliEigenvalues.jA_mul_comm_of_ne A hb.symm]

include μ hCS h𝒱 in
theorem tau_ex (htop : SmoothVectorsStableUnderDerivatives) (i : ι) (p : Fin f.n × Fin f.n × Bool) (g : G k f.n) :
    ∃ τ : AdelicBoundedContinuous k f.n →ₗ[ℂ] ℂ, (∀ v ∈ 𝒱, τ v = lie (jA A i) (RealBasisMatrix₂ 𝕜 p) v g) ∧ Ctv (DerivativeWordsBound A) 𝒱 τ := by
  have T := fun v hv => htop k 𝕜 μ ι A f M 𝒰 𝒱 hCS h𝒱 v hv
  have hfun : ∀ v ∈ 𝒱, ∀ g, vectorDerivative (RepresentationAtInfinitePlace A i) p v g = lie (jA A i) (RealBasisMatrix₂ 𝕜 p) v g := fun v hv g => congrFun ((T v hv).2.2 i p).2.1 g
  have dl := fun v hv => ((T v hv).2.2 i p).2.2.2
  have d0 : vectorDerivative (RepresentationAtInfinitePlace A i) p (0 : AdelicBoundedContinuous k f.n) = 0 := by simp [vectorDerivative]
  let φ : 𝒱 →ₗ[ℂ] ℂ :=
    { toFun := fun v => vectorDerivative (RepresentationAtInfinitePlace A i) p v.1 g
      map_add' := fun v v' => by
        have := dl v.1 v.2 v'.1 v'.2 1
        rw [one_smul, one_smul] at this
        show vectorDerivative (RepresentationAtInfinitePlace A i) p (v.1 + v'.1) g = _
        rw [this]; rfl
      map_smul' := fun a v => by
        have := dl v.1 v.2 0 𝒱.zero_mem a
        rw [add_zero, d0, add_zero] at this
        show vectorDerivative (RepresentationAtInfinitePlace A i) p (a • v.1) g = _
        rw [this]; rfl }
  obtain ⟨τ, hτ⟩ := φ.exists_extend
  have hτv : ∀ v (hv : v ∈ 𝒱), τ v = lie (jA A i) (RealBasisMatrix₂ 𝕜 p) v g := fun v hv => by
    rw [← hfun v hv]; exact LinearMap.congr_fun hτ ⟨v, hv⟩
  refine ⟨τ, hτv, 1, 1, fun v hv B hB => ?_⟩
  rw [hτv v hv, one_mul]
  exact hB [(i, p)] (by simp) g

include hCS h𝒱 in
theorem fieldOther (htop : SmoothVectorsStableUnderDerivatives) (hint : St_int) {b i : ι} (hb : b ≠ i) (p : Fin f.n × Fin f.n × Bool) {F : GL (Fin f.n) 𝕜 → ℂ} (hF : Cpt (ex0 F))
    {u u' : AdelicBoundedContinuous k f.n} (hu' : u' ∈ 𝒱) (hu : (u : G k f.n → ℂ) = cJ μ A b F u') (g : G k f.n) :
    lie (jA A i) (RealBasisMatrix₂ 𝕜 p) u g = cJ μ A b F (lie (jA A i) (RealBasisMatrix₂ 𝕜 p) u') g := by
  obtain ⟨τ, hτv, hct⟩ := tau_ex μ A hCS h𝒱 htop i p g
  obtain ⟨u₂, hu₂, e₂, -, h₂⟩ := hint k 𝕜 μ ι A f M 𝒰 𝒱 τ hμ hCS h𝒱 hct b F (km μ hF) u' hu'
  have eu : u₂ = u := DFunLike.coe_injective (e₂.trans hu.symm)
  rw [eu] at h₂ hu₂
  rw [← hτv u hu₂, h₂]
  unfold cJ
  congr 1
  funext x
  have hm : RepresentationAtInfinitePlace A b x u' ∈ 𝒱 := (htop k 𝕜 μ ι A f M 𝒰 𝒱 hCS h𝒱 u' hu').1 (A.infinitePlaceEmbedding₃ b x)
  rw [hτv _ hm, lie_placeTranslate_apply A hb]

end GeneralLinearForms.Proofs₂.ConvolutionDerivatives

import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.LocalFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RepresentationTheory.SchurLemma.ProductEigenvalue
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.CuspFormConvolution.InnerProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.OrthogonalComplement.InnerProductFunctional
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.Coefficients

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.CuspFormJointEigenvectors

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜} {ι : Type} [Fintype ι]
  {A : UniformInfinitePlaces k 𝕜 ι} {f : Form k} {M : (Ad k)ˣ} {𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)}

def RestrictedRightTranslation₂ (hcs : IsClosedInvariantFormSpace f M 𝒰) (x : GL (Fin f.n) (RankinSelbergDefinitions.EE k)) : 𝒰 →ₗ[ℂ] 𝒰 :=
  (RightTranslationOperator₂ (jE x)).toLinearMap.restrict fun v hv => (hcs.2 v hv).2.2.2 x

theorem Rr_apply_eq_mul_jE (hcs : IsClosedInvariantFormSpace f M 𝒰) (x : GL (Fin f.n) (RankinSelbergDefinitions.EE k)) (v : 𝒰) (g : G k f.n) : (RestrictedRightTranslation₂ hcs x v).1 g = v.1 (g * jE x) := rfl

theorem Rr_one_apply (hcs : IsClosedInvariantFormSpace f M 𝒰) (a : 𝒰) : RestrictedRightTranslation₂ hcs 1 a = a := by
  refine Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)
  rw [Rr_apply_eq_mul_jE, map_one, mul_one]

theorem Rr_Rr_eq_Rr_mul (hcs : IsClosedInvariantFormSpace f M 𝒰) (x z : GL (Fin f.n) (RankinSelbergDefinitions.EE k)) (a : 𝒰) : RestrictedRightTranslation₂ hcs x (RestrictedRightTranslation₂ hcs z a) = RestrictedRightTranslation₂ hcs (x * z) a := by
  refine Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)
  rw [Rr_apply_eq_mul_jE, Rr_apply_eq_mul_jE, Rr_apply_eq_mul_jE, (jE).map_mul, mul_assoc]

theorem restrictedRightTranslation_adjoint [IsFiniteMeasure (mu0 k f.n)] (hipT : ClassAdmissibility.ClassInnerProductProperties) (hcs : IsClosedInvariantFormSpace f M 𝒰) (x : GL (Fin f.n) (RankinSelbergDefinitions.EE k)) (a b : 𝒰) :
    bf 𝒰 (RestrictedRightTranslation₂ hcs x a) b = bf 𝒰 a (RestrictedRightTranslation₂ hcs x⁻¹ b) := by
  rcases (hcs.2 a.1 a.2).1 with ha | ha
  · have : a = 0 := Subtype.ext ha
    subst this; simp
  rcases (hcs.2 b.1 b.2).1 with hb | hb
  · have : b = 0 := Subtype.ext hb
    subst this; simp
  have := (hipT k f a.1 b.1 ha hb).2.1 (jE x)
  show ip (fun g => a.1 (g * jE x)) b.1 = ip a.1 (fun g => b.1 (g * jE x⁻¹))
  rw [map_inv]; exact this

theorem s_df [IsFiniteMeasure (mu0 k f.n)] (hipT : ClassAdmissibility.ClassInnerProductProperties) (hcs : IsClosedInvariantFormSpace f M 𝒰) (a : 𝒰) (h : bf 𝒰 a a = 0) : a = 0 := by
  rcases (hcs.2 a.1 a.2).1 with ha | ha
  · exact Subtype.ext ha
  · exact absurd h (hipT k f a.1 a.1 ha ha).2.2

theorem s_cs [IsFiniteMeasure (mu0 k f.n)] (a b : 𝒰) : bf 𝒰 b a = conj (bf 𝒰 a b) := (GeneralLinearForms.Proofs₂.InnerProductFunctional.conj_innerProduct a.1 b.1).symm

theorem cJ_translate_of_comm {n : ℕ} (j : ι) (F : GL (Fin n) 𝕜 → ℂ) (v : G k n → ℂ) (h0 : G k n) (hc : ∀ z, h0 * jA A j z = jA A j z * h0) (g : G k n) :
    cJ μ A j F (fun g => v (g * h0)) g = cJ μ A j F v (g * h0) := by
  unfold cJ
  congr 1; funext z
  show F z * v (g * jA A j z * h0) = F z * v (g * h0 * jA A j z)
  rw [mul_assoc, mul_assoc, hc]

theorem comm_y (hpjE : ElementAtInfinityEqProductOfParts) {n : ℕ} {i : ι} {y : GL (Fin n) (RankinSelbergDefinitions.EE k)} (hy : A.gI i y = 1) (z : GL (Fin n) 𝕜) :
    (jE y : G k n) * jA A i z = jA A i z * jE y := by
  have e : (jA A i z : G k n) = pj A (MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i z) := by
    have := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.prod_place_embedding_mul_mulSingle A (1 : ι → GL (Fin n) 𝕜) i z
    rw [one_mul] at this
    rw [this, GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.productEmbedding_eq_hom, map_one, one_mul]
  rw [e, hpjE k 𝕜 ι A n y, GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.productEmbedding_eq_hom, GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.productEmbedding_eq_hom, ← map_mul, ← map_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp [hy]
  · simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj]

theorem form_convolution_eq_zero_of_orthogonal [IsFiniteMeasure (mu0 k f.n)] (hU : KernelOperatorPreservesInvariantSpace) (hμ : μ.IsAddHaarMeasure) (hcs : IsClosedInvariantFormSpace f M 𝒰) (i : ι) (β : Mx f.n 𝕜 → ℝ) (hβ : IsSymmetricBumpKernel β)
    (B : Module.End ℂ 𝒰) (hB : ∀ φ : 𝒰, ⇑(B φ).1 = cJ μ A i (fun x => (β x.val : ℂ)) φ.1) (a w : 𝒰)
    (h : ∀ x, bf 𝒰 (RestrictedRightTranslation₂ hcs (A.infinitePlaceEmbedding₃ i x) a) w = 0) : bf 𝒰 a (B w) = 0 := by
  have h1 : bf 𝒰 a (B w) = bf 𝒰 (B a) w := (integral_convolution_mul_conj_symm hU hμ hcs i β hβ B hB a w).symm
  have hk := km hμ hβ
  have hi : IGc μ fun x : GL (Fin f.n) 𝕜 => (β x.val : ℂ) := by simpa using hk.2 0
  have h2 := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.swapI (μ := μ) (fun x : GL (Fin f.n) 𝕜 => (β x.val : ℂ)) hk.1 hi a.1 w.1 (jA A i) (GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i)
  have h3 : bf 𝒰 (B a) w = ∫ h, GeneralLinearIntegral μ (fun x => (β x.val : ℂ) * a.1 (h * jA A i x)) * conj (w.1 h) ∂mu0 k f.n := by
    rw [innerProductForm_apply, hB]; rfl
  rw [h1, h3, ← h2]
  have h4 : (fun x : GL (Fin f.n) 𝕜 => (β x.val : ℂ) * ip (fun h => a.1 (h * jA A i x)) w.1) = fun x => (β x.val : ℂ) * 0 := by
    funext x; rw [show ip (fun h => a.1 (h * jA A i x)) w.1 = 0 from h x]
  rw [h4, GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const, mul_zero]

end GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue

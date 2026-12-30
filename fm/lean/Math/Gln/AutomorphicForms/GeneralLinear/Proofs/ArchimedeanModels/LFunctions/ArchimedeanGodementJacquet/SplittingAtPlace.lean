import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FiniteDimension
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.Embeddings
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetSchwartzIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {n : ℕ} (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ)

theorem placeComponent_val_apply₂ (i : k →+* ℂ) (x : GL (Fin n) (EE k)) (a b : Fin n) : (A.gI i x).val a b = A.E (x.val a b) i := rfl

theorem placeComponent_ext {x y : GL (Fin n) (EE k)} (h : ∀ i, A.gI i x = A.gI i y) : x = y := by
  refine Units.ext (Matrix.ext fun a b => A.E.injective (funext fun i => ?_))
  rw [← placeComponent_val_apply₂, ← placeComponent_val_apply₂, h]

theorem gI_transposeInv (i : k →+* ℂ) (y : GL (Fin n) (EE k)) : A.gI i (transposeInverse₃ y) = transposeInverse₃ (A.gI i y) :=
  GeneralLinearForms.Proofs₂.LongWeylElement.map_invTranspose₄ _ y

def rest (o : GL (Fin n) (EE k)) : GL (Fin n) (EE k) := (A.infinitePlaceEmbedding₃ τ (A.gI τ o))⁻¹ * o

theorem placeComponent_rest_eq_ite (o : GL (Fin n) (EE k)) (i : k →+* ℂ) : A.gI i (rest A τ o) = if i = τ then 1 else A.gI i o := by
  unfold rest
  rw [map_mul, map_inv]
  by_cases h : i = τ
  · subst h; rw [GeneralLinearForms.Proofs₂.AdmissibilityTransfer.placeProjection_placeInclusion, if_pos rfl, inv_mul_cancel]
  · rw [GeneralLinearForms.Proofs₂.AdmissibilityTransfer.placeProjection_placeInclusion_of_ne A h, if_neg h, inv_one, one_mul]

theorem transposeInv_one_real : transposeInverse₃ (1 : GL (Fin n) ℝ) = 1 := by
  apply Units.ext; show ((1 : GL (Fin n) ℝ).inv)ᵀ = 1; simp

theorem transposeInv_rest_eq_self {o : GL (Fin n) (EE k)} (h : transposeInverse₃ o = o) : transposeInverse₃ (rest A τ o) = rest A τ o := by
  refine placeComponent_ext A fun i => ?_
  rw [gI_transposeInv, placeComponent_rest_eq_ite]
  by_cases hi : i = τ
  · simp only [hi, if_true, transposeInv_one_real]
  · simp only [hi, if_false]; rw [← gI_transposeInv, h]

theorem transposeInv_placeComponent_of_fixed {o : GL (Fin n) (EE k)} (h : transposeInverse₃ o = o) : transposeInverse₃ (A.gI τ o) = A.gI τ o := by rw [← gI_transposeInv, h]

theorem split0 (o : GL (Fin n) (EE k)) (x : GL (Fin n) ℝ) : o * A.infinitePlaceEmbedding₃ τ x = A.infinitePlaceEmbedding₃ τ (A.gI τ o * x) * rest A τ o := by
  refine placeComponent_ext A fun i => ?_
  rw [map_mul, map_mul, placeComponent_rest_eq_ite]
  by_cases hi : i = τ
  · subst hi; simp only [GeneralLinearForms.Proofs₂.AdmissibilityTransfer.placeProjection_placeInclusion, if_true, mul_one]
  · simp only [GeneralLinearForms.Proofs₂.AdmissibilityTransfer.placeProjection_placeInclusion_of_ne A hi, hi, if_false, mul_one, one_mul]

theorem split (o : GL (Fin n) (EE k)) (x : GL (Fin n) ℝ) : (jE o : G k n) * jA A τ x = jA A τ (A.gI τ o * x) * jE (rest A τ o) := by
  show jE o * jE (A.infinitePlaceEmbedding₃ τ x) = jE (A.infinitePlaceEmbedding₃ τ _) * jE _
  rw [← map_mul, ← map_mul, split0]

end GeneralLinearForms.Proofs₂.GodementJacquetSchwartzIntegrability

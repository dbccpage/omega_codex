import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EmbeddingContinuity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantOperatorContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays GeneralLinearForms.DeterminantOperators

variable {k : Type} [Field k] [NumberField k]

theorem cont_single {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [Zero X] (i : ι) :
    Continuous (fun x : X => (Pi.single i x : ι → X)) := by
  refine continuous_pi fun l => ?_
  by_cases h : l = i
  · subst h; simp only [Pi.single_eq_same]; exact continuous_id
  · simpa [Pi.single_apply, h] using continuous_const

theorem continuous_embeddingComponentMap (σ : k →+* ℂ) : Continuous (uS σ) := by
  unfold uS
  by_cases h : (InfinitePlace.mk σ).IsReal
  · simp only [dif_pos h]
    exact ((cont_single _).comp Complex.continuous_re).prodMk continuous_const
  · simp only [dif_neg h]
    refine continuous_const.prodMk ((cont_single _).comp ?_)
    by_cases h' : (InfinitePlace.mk σ).embedding = σ
    · simp only [if_pos h']; exact continuous_id
    · simp only [if_neg h']; exact Complex.continuous_conj

theorem key {𝕜 : Type} [RCLike 𝕜] (n : ℕ) (σ : k →+* ℂ) (e : (InfinitePlace.mk σ).Completion ≃+* 𝕜) (c : 𝕜 → ℂ) (hc : Continuous c)
    (h : ∀ t : 𝕜, pinf ((Pi.single (M := fun w : InfinitePlace k => w.Completion) (InfinitePlace.mk σ) (e.symm t), 0) : Ad k) = uS σ (c t)) :
    Continuous (infinitePlaceEmbedding (n := n) _ e) := by
  unfold infinitePlaceEmbedding
  refine GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.cont_emb _ ?_
  show Continuous fun t : 𝕜 => ((Pi.single (M := fun w : InfinitePlace k => w.Completion) (InfinitePlace.mk σ) (e.symm t), 0) : Ad k)
  have h2 : (fun t : 𝕜 => ((Pi.single (M := fun w : InfinitePlace k => w.Completion) (InfinitePlace.mk σ) (e.symm t), 0) : Ad k))
      = fun t => infiniteInclusion (uS σ (c t)) := by
    funext t
    rw [← h t]
    exact Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace k).symm_apply_apply _).symm rfl
  rw [h2]
  exact GeneralLinearForms.Proofs₂.AdeleNormBasics.continuous_einf.comp ((continuous_embeddingComponentMap σ).comp hc)

theorem main : ArchimedeanPlaceCoordinates → ArchimedeanInclusionContinuous := fun H k _ _ n σ =>
  ⟨fun e => key n σ e _ Complex.continuous_ofReal ((H k σ).1 e),
   fun e he hx => key n σ e _ continuous_id ((H k σ).2 e he hx)⟩

end GeneralLinearForms.Proofs₂.DeterminantOperatorContinuity

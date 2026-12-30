import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.WellDefinedness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical

namespace ArtinAllFieldsLemmas.LocalIdeleEmbedding

variable (K : Type) [Field K] [NumberField K]

theorem update_one_integral (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletion K) :
    ∀ᶠ w' in Filter.cofinite,
      Function.update (fun v : HeightOneSpectrum (𝓞 K) => (1 : v.adicCompletion K)) w x w' ∈
        w'.adicCompletionIntegers K := by
  filter_upwards [(Set.finite_singleton w).compl_mem_cofinite] with v hv
  rw [Function.update_of_ne (by simpa using hv)]
  exact one_mem _

def single (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletion K) : FiniteAdeleRing (𝓞 K) K :=
  ⟨Function.update (fun v => (1 : v.adicCompletion K)) w x, update_one_integral K w x⟩

theorem single_same (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletion K) : single K w x w = x :=
  Function.update_self w x (fun v => (1 : v.adicCompletion K))

theorem single_ne (w : HeightOneSpectrum (𝓞 K)) (x : w.adicCompletion K)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ≠ w) : single K w x v = 1 :=
  Function.update_of_ne hv x (fun v => (1 : v.adicCompletion K))

theorem single_mul (w : HeightOneSpectrum (𝓞 K)) (x y : w.adicCompletion K) (h : x * y = 1) :
    single K w x * single K w y = 1 := by
  apply RestrictedProduct.ext
  intro v
  show single K w x v * single K w y v = 1
  by_cases hv : v = w
  · subst hv; rw [single_same, single_same, h]
  · rw [single_ne K w x v hv, single_ne K w y v hv, mul_one]

end ArtinAllFieldsLemmas.LocalIdeleEmbedding

open ArtinAllFieldsLemmas.LocalIdeleEmbedding in
theorem ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headIdeles_holds : ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.HeadIdeles := by
  unfold ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.HeadIdeles
  intro K _ _ w x hx
  exact ⟨⟨single K w x, single K w x⁻¹, single_mul K w x x⁻¹ (mul_inv_cancel₀ hx),
    single_mul K w x⁻¹ x (inv_mul_cancel₀ hx)⟩, single_same K w x, fun v hv => single_ne K w x v hv⟩

import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedDeterminant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.DedekindDomain.CompletionBaseChange
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField IsDedekindDomain Filter

namespace ArtinGaloisProofs.HeckeCharacterRestriction

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def infMap (u : InfinitePlace K) : (u.comap (algebraMap F K)).Completion →+* u.Completion :=
  @NumberField.LiesOver.completionMap F K _ _ _ (u.comap (algebraMap F K)) u ⟨rfl⟩

theorem infMap_cont (u : InfinitePlace K) : Continuous (infMap (F := F) u) :=
  @NumberField.LiesOver.continuous_completionMap F K _ _ _ (u.comap (algebraMap F K)) u ⟨rfl⟩

theorem infMap_alg (u : InfinitePlace K) (y : F) :
    infMap (F := F) u (algebraMap F _ y) = algebraMap K u.Completion (algebraMap F K y) := by
  have := @NumberField.LiesOver.completionMap_coe F K _ _ _ (u.comap (algebraMap F K)) u ⟨rfl⟩
    (WithAbs.toAbs _ y)
  exact this

theorem infDense (v : InfinitePlace F) : DenseRange (algebraMap F v.Completion) := by
  exact (InfinitePlace.Completion.denseRange_coe v).comp (WithAbs.equiv v.1).symm.surjective.denseRange
    (InfinitePlace.Completion.continuous_coe v)

theorem inf_unique (u : InfinitePlace K) (f : (u.comap (algebraMap F K)).Completion →+* u.Completion)
    (hf : Continuous f) (h : ∀ y : F, f (algebraMap F _ y) = algebraMap K _ (algebraMap F K y))
    (x : (u.comap (algebraMap F K)).Completion) : infMap u x = f x :=
  congrFun ((infDense _).equalizer (infMap_cont u) hf (funext fun y => by
    simp only [Function.comp_apply, h, infMap_alg])) x

end
section fin
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
open HeightOneSpectrum

def ext' (u : HeightOneSpectrum (𝓞 K)) : (u.under (𝓞 F)).Extension (𝓞 K) := ⟨u, rfl⟩

def finMap (u : HeightOneSpectrum (𝓞 K)) :
    (u.under (𝓞 F)).adicCompletion F →+* u.adicCompletion K :=
  (Extension.adicCompletionSemialgHom F K (ext' (F := F) u)).toRingHom

theorem finMap_cont (u : HeightOneSpectrum (𝓞 K)) : Continuous (finMap (F := F) u) :=
  Extension.adicCompletionSemialgHom_continuous F K (ext' (F := F) u)

theorem finMap_alg (u : HeightOneSpectrum (𝓞 K)) (y : F) :
    finMap (F := F) u (algebraMap F _ y) = algebraMap K (u.adicCompletion K) (algebraMap F K y) :=
  (Extension.adicCompletionSemialgHom F K (ext' (F := F) u)).commutes y

theorem finMap_int (u : HeightOneSpectrum (𝓞 K)) :
    Set.MapsTo (finMap (F := F) u) ((u.under (𝓞 F)).adicCompletionIntegers F) (u.adicCompletionIntegers K) :=
  Set.mapsTo_iff_image_subset.mpr
    (Extension.adicCompletionSemialgHom_image_adicCompletionIntegers F K (ext' (F := F) u))

theorem fin_unique (u : HeightOneSpectrum (𝓞 K)) (f : (u.under (𝓞 F)).adicCompletion F →+* u.adicCompletion K)
    (hf : Continuous f) (h : ∀ y : F, f (algebraMap F _ y) = algebraMap K _ (algebraMap F K y))
    (x : (u.under (𝓞 F)).adicCompletion F) : finMap u x = f x :=
  congrFun ((denseRange_algebraMap (R := 𝓞 F) (K := F) _).equalizer (finMap_cont u) hf (funext fun y => by
    simp only [Function.comp_apply, h, finMap_alg])) x

theorem under_tendsto : Tendsto (fun u : HeightOneSpectrum (𝓞 K) => u.under (𝓞 F)) cofinite cofinite := by
  intro s hs
  rw [Filter.mem_map, Filter.mem_cofinite]
  rw [Filter.mem_cofinite] at hs
  exact preimage_comap_finite (𝓞 F) F K (𝓞 K) _ hs

def finAd : FiniteAdeleRing (𝓞 F) F →+* FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.mapAlongRingHom (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) (fun u => u.under (𝓞 F)) under_tendsto
    (fun u => finMap u) (Eventually.of_forall fun u => finMap_int u)

theorem finAd_apply (a : FiniteAdeleRing (𝓞 F) F) (u : HeightOneSpectrum (𝓞 K)) :
    finAd a u = finMap u (a (u.under (𝓞 F))) := rfl

theorem finAd_cont : Continuous (finAd (F := F) (K := K)) :=
  RestrictedProduct.mapAlong_continuous _ _ _ under_tendsto _
    (Eventually.of_forall fun u => finMap_int u) fun u => finMap_cont u

end fin
end ArtinGaloisProofs.HeckeCharacterRestriction

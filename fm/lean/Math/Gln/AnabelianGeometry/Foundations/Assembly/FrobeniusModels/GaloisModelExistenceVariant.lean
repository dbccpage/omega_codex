import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.GaloisModelExistence
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.InclusionStatement

noncomputable section

namespace PadicSections
namespace G
namespace WittFunctionFieldModel

open HE KummerReductionSourceData TruncatedWittModel Hzk

theorem galois_model_of_parts_inclusion (h1 : FactsHold) (h2 : GeoOfAx) (h3 : GeoOfTr) (h4 : PolynomialInGeneratorsOffSupport) (h5 : UnitUp)
    (h6 : GeoOfGal) (h7 : FunctionFieldModelInclusion) : ModelConstruction.GaloisModelExistence := by
  intro p _ K _ X _ hX om ha ist b y Fs th hy hMD hSS Kt hfd hgal hKt htht hres
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  have hK : B.IsFunField X.k K := hX.2.2.1
  obtain ⟨hA, hB, hC, Fb, hD⟩ := hMD
  have hb : MDb X.k y Fs th Fb := ⟨hA, hB, hC, hD⟩
  obtain ⟨tht, hA', hB', hC', Fbt, hD'⟩ := htht
  have hb' : MDb X.k (algebraMap K Kt y) Fs tht Fbt := ⟨hA', hB', hC', hD'⟩
  have hh : ∀ i, X.h i ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K) X.k, v ∉ NonUnitPlacesOfTranslates X.k y Fs → v.valuation (X.h i) = 1 :=
    fun i => ⟨(hX.2.2.2.2.2.2.2.2.1 i).1,
      fun v hv hvS => (hX.2.2.2.2.2.2.2.2.1 i).2 v hv (fun h => hvS (hSS h))⟩
  choose hP0 hP0s using fun i => h4 p X.k K hK y Fs th Fb hb (X.h i) (hh i).1 (hh i).2
  have hht : ∀ i, algebraMap K Kt (X.h i) ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := Kt) X.k,
      v ∉ NonUnitPlacesOfTranslates X.k (algebraMap K Kt y) Fs → v.valuation (algebraMap K Kt (X.h i)) = 1 :=
    fun i => ⟨(map_ne_zero _).mpr (hh i).1, h5 X.k K Kt hfd y Fs (X.h i) (hh i).1 (hh i).2⟩
  choose hP1 hP1s using fun i =>
    h4 p X.k Kt hKt (algebraMap K Kt y) Fs tht Fbt hb' _ (hht i).1 (hht i).2
  have hf := h1 p X.k K hK y Fs th Fb hb om ha (qq X) rfl
  have hf' := h1 p X.k Kt hKt (algebraMap K Kt y) Fs tht Fbt hb' om ha (qq X) rfl
  have hist : algebraMap K Kt (X.h ist) = (algebraMap K Kt y) ^ (p ^ b) := by rw [hy, map_pow]
  refine ⟨GeoOf om hP0 hf, GeoOf om hP1 hf',
    h2 p X.k K hK y Fs th Fb hb om ha (qq X) rfl _ hP0 hf,
    h3 p X.k K hK y Fs th Fb hb om ha (qq X) rfl _ X.h hh hP0 hP0s hf,
    h2 p X.k Kt hKt (algebraMap K Kt y) Fs tht Fbt hb' om ha (qq X) rfl _ hP1 hf',
    h6 p K X hX om ha Kt hfd (algebraMap K Kt y) Fs tht Fbt hb' hgal hKt hres _ hht hP1 hP1s ist b
      hist hf',
    h7 p K X hX om ha Kt hfd hKt y Fs th Fb hb tht Fbt hb' hP0 hP1 (fun i => by rw [hP0s i, hP1s i]) hf hf'⟩

end WittFunctionFieldModel
end G
end PadicSections

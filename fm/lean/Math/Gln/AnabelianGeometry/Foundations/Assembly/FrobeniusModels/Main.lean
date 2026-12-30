import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GaloisExistenceStatement
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel

noncomputable section

namespace PadicSections
namespace G
namespace ModelConstruction

open HE KummerReductionSourceData TruncatedWittModel Hzk

theorem modelsAfterBaseChange'_of (h1 : MkG) (h2 : GaloisModelExistence) (h3 : HzMdG.GeoAx) (h4 : WittQuotientArtinian) (h5 : DigitWordLemmaGaloisCover) :
    ModelsWithoutBaseChange := by
  intro p _ K _ X hX hRat om ha
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  have hK : B.IsFunField X.k K := hX.2.2.1
  have : NeZero (qq X) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨⟨y0, F0, th0, hMD0, hS⟩, hj⟩ := hRat
  have hh : ∀ i, X.h i ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K) X.k, v ∉ NonUnitPlacesOfTranslates X.k y0 F0 → v.valuation (X.h i) = 1 := by
    intro i; rw [← hS]; exact hX.2.2.2.2.2.2.2.2.1 i
  obtain ⟨G, hGa, hGt⟩ := h1 p X.k K hK y0 F0 th0 hMD0 (Idx X.J X.t) X.h hh om ha (qq X) rfl
  obtain ⟨hq2, hart⟩ := h4 p X.k om (qq X) rfl
  have hAx : G.toModel.IsNonemptyWordModel := h3 _ _ _ _ G hq2 hart hGa
  have hTr : TraceFormulaOnWittModel X om X.S G.toModel := by rw [hS]; exact hGt
  refine ⟨G.toModel, hAx, hTr, ?_⟩
  intro W0 Mv hW hMv _ hTgt j
  obtain ⟨ist, hist, b, y, Fs, th, hy, hMD, hSS, Kt, hfd, hgal, hKt, htht, hres⟩ := hj j
  have hy' : X.h ist = y ^ (p ^ b) := by rw [hy, ringChar.eq X.k p]
  obtain ⟨Gu, Gt, hu1, hu2, ht1, ht2, hio⟩ :=
    h2 p K X hX om ha ist b y Fs th hy' hMD hSS Kt hfd hgal hKt htht hres
  exact h5 p K X hX om ha j ist hist b y Fs th hy' hMD hSS Kt hfd hgal hKt htht hres G.toModel hAx
    hTr Gu Gt hu1 hu2 ht1 ht2 hio W0 Mv hW hMv hTgt

end ModelConstruction
end G
end PadicSections

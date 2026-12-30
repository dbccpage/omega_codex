import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField
namespace ArtinAllFieldsLemmas.KatzExistence
open ArtinSoluble ArtinSoluble.Z

theorem main (p : ℕ) [Fact p.Prime] : ArtinAllFieldsProofs.Z.G.KatzMeasureExists (p := p) := by
  unfold ArtinAllFieldsProofs.Z.G.KatzMeasureExists ArtinAllFieldsProofs.Z.G.SExist
  intro hNF hStd hSet hLev hTr hKatz B hB hC hT π S hπ hG hM
  have : NumberField (ArtinAllFieldsProofs.Z.G.fieldE B) := hNF B
  have : NumberField π.K := π.numberField
  obtain ⟨hle, htc⟩ := hSet B π.K hG
  let := ArtinAllFieldsProofs.Z.G.algOf B hle
  have hL := hLev B π.K hle S hM
  obtain ⟨Θ, hΘ, -⟩ :=
    (hT p B.ι (ArtinAllFieldsProofs.Z.G.fieldE B) (ArtinAllFieldsProofs.Z.G.embE B) (hStd B hB) π.K).1 _ hL
  obtain ⟨rec, hrec⟩ := hC.1 π.K htc (ArtinAllFieldsProofs.Z.G.levelOf π.K S) hL.finite
  obtain ⟨θ, hθ, -⟩ := hTr π.K S rec hrec Θ
  exact ⟨θ, hKatz B hB hC π S hπ hG hM hle rec hrec Θ hΘ θ hθ⟩

end ArtinAllFieldsLemmas.KatzExistence

theorem ArtinAllFieldsProofs.Z.G.hSExistAll_holds : ArtinAllFieldsProofs.Z.G.KatzMeasureExistsAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.KatzMeasureExistsAllPrimes
  intro p _
  exact ArtinAllFieldsLemmas.KatzExistence.main p

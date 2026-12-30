import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.Basic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.CoefficientWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.CuspidalOrIsobaric
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.ArchimedeanParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter
noncomputable section

theorem ArtinGalois.CuspidalOccurrence.wtConv_holds : ArtinGalois.CuspidalOccurrence.WtConv := by
  unfold ArtinGalois.CuspidalOccurrence.WtConv
  intro h2 B D lam V _ _ σ hσ U Uw S f A hn hLev hs hA hGE
  obtain ⟨i, hi⟩ := hGE
  obtain ⟨Pi, hW, hPi⟩ := ArtinGaloisProofs.WeightConventionPairing.cusp D h2 lam σ (ArtinGaloisProofs.WeightConventionPairing.isWt hσ) hLev f hn hs A hA i hi
  exact ArtinGaloisProofs.WeightConventionPairing.hasWt_of lam f hn hs A (hLev.2.1.eventually_cofinite_notMem.mono hA) Pi hW hPi

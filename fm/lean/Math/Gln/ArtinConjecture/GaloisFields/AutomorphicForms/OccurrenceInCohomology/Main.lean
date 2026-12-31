import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.OccurrenceInCohomology.Hypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.OccurrenceInCohomology.Core
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.CuspidalOccurrence.occurrenceOfLevelConjugation_holds : ArtinGalois.CuspidalOccurrence.OccurrenceOfLevelConjugation := by
  unfold ArtinGalois.CuspidalOccurrence.OccurrenceOfLevelConjugation ArtinGalois.CuspidalOccurrence.OccurrenceInSomeDegree
  intro hBS hWB hFL hLC hIn B D lam V _ _ σ hσ U Uw S f A hn hLev hSph hSat hWt hψ
  obtain ⟨U', Uw', hLev', hKO, -, hiff, hψT⟩ := hLC D σ U Uw S A hLev
  obtain ⟨wt, hwt⟩ := hBS D lam σ hσ
  obtain ⟨Pi, hPi⟩ := ArtinGaloisProofs.occ.piOf_ex D f hn
  have hPiW := hWB D lam σ wt hσ hwt f hn Pi hSph hWt hPi
  choose y hy using hFL D U' Uw' S f A hn Pi hLev' hSph hSat hPi (hψT f hn hψ)
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.occ.exists_generalizedEigenspace_ne_bot D (ArtinGaloisProofs.occ.a2i_of_in hIn) hIn.1.2.2.2.2.2 wt σ hwt U' Uw' S A hLev' hKO Pi hPiW y
    (fun w => (hy w).1) (fun w => (hy w).2.1) (fun w hw => (hy w).2.2 hw)
  exact ⟨i, (hiff i).2 hi⟩

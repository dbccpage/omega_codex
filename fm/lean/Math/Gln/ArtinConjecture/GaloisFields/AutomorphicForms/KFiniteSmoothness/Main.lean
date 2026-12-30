import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.KFiniteSmoothness.SmoothTransfer
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.KFiniteSmoothness.JointSmoothness
set_option autoImplicit false
open scoped Classical
noncomputable section
theorem ArtinGalois.HarmonicFormComparison.kFiniteSmoothOfModule_holds : ArtinGalois.HarmonicFormComparison.KFiniteSmoothOfModule := by
  unfold ArtinGalois.HarmonicFormComparison.KFiniteSmoothOfModule ArtinGalois.HarmonicFormComparison.KFiniteLevelVectorsSmooth
  intro hPM _ B D j wt V _ _ σ ρi _ _ U Uw S f A hn hL hSph hRA _ _ M hM F hF
  obtain ⟨e, Pi, he, hu, hR⟩ := hPM D f hn hSph hRA
  have h1 := ArtinGaloisProofs.KTypeSmoothness.fin_mem D j he hR hL hM hF
  have hN : 0 < D.N := B.fp.out.pos
  have h3 := ArtinGaloisProofs.KTypeSmoothness.smth_comp_of_jSm D j he (ArtinGaloisProofs.KTypeSmoothness.joint' Pi hN hu h1)
  simpa using h3

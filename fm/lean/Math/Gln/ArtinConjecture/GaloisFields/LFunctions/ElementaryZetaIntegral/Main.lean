import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.IntegralIdentity
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding

theorem ArtinGalois.LocalZetaUnfolding.elementaryZetaIdentity_holds : ArtinGalois.LocalZetaUnfolding.ElementaryZetaIdentity := by
  unfold ArtinGalois.LocalZetaUnfolding.ElementaryZetaIdentity ArtinGalois.LocalZetaUnfolding.ForAllElementaryFunctions
  intro _ x n σ D W f m Φ hn _ hW hΦ hinv
  exact ⟨ArtinGaloisProofs.ElementaryZetaIntegral.Vf_mem_whittakerModel hΦ.2.1 hΦ.2.2.1 hW, 0, fun s _ => ArtinGaloisProofs.ElementaryZetaIntegral.sd1_eq_const_mul_psiJ hn hW hinv hΦ s⟩

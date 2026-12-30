import Gln.ArtinConjecture.GaloisFields.Families.ModelComparison.OpenIdealMatching
import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.heckeMatchingOfLevelLowering_holds : ArtinGalois.Fam.HeckeMatchingOfLevelLowering := by
  unfold ArtinGalois.Fam.HeckeMatchingOfLevelLowering
  intro hLD hOU hAK hops hG _ hOF
  unfold ArtinGalois.Fam.HeckeMatchingAtPowerIdeals
  intro B D c W0 C hN hS hSp n j
  obtain ⟨πU, hπ, hK⟩ := ArtinGaloisProofs.fmc0.top hops hG hOF W0 C hSp
  obtain ⟨c1, hc1⟩ := hOU B D c W0 n j
  refine ⟨πU, hπ, c1, fun cc hcc k => ?_⟩
  obtain ⟨K, hKk⟩ := hK n _ (hAK B D c n j k)
  exact ArtinGaloisProofs.fmc0.desc (P := fun cc => ArtinGalois.Fam.MatchT W0 C πU n (ArtinGalois.Fam.aK D c n j k) cc)
    (fun cc h hs => hLD B D c W0 C hN hS hSp πU hπ n _ (hAK B D c n j k) cc (hc1 k cc h) (hc1 k (cc + 1) (by omega)) hs)
    K hKk cc hcc

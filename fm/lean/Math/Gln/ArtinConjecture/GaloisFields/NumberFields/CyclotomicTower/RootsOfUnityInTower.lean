import Gln.ArtinConjecture.GaloisFields.Statements.CyclotomicTower.RootsOfUnityInTower
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.FieldConditions

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

theorem ArtinGalois.AutomorphyLiftingGlobalData.muIn_holds : ArtinGalois.AutomorphyLiftingGlobalData.MuIn := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.MuIn ArtinGalois.BNodes.ForAllGlobalDataTen
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 n
  obtain ⟨hFΩ, -, -, -, -, hcyc⟩ := d10.hΩ
  have hcK : DworkFamily.St.cyc p ≤ d9.K ⊔ d10.Ω := le_sup_right.trans le_sup_left
  refine ArtinGaloisProofs.B3setup.le_of_gal fun g hg => ?_
  exact ArtinGaloisProofs.B3setup.cyc_fix d3.ge7 (ArtinGaloisProofs.B3setup.fd_F d9) hFΩ (fun F' h1 h2 h3 => (hcyc F' h1 h2 h3).1)
    (ArtinGaloisProofs.EvenDegree.mem_gal_of_le_of_mem_gal le_sup_right hg) (ArtinGaloisProofs.EvenDegree.mem_gal_of_le_of_mem_gal hcK hg) n

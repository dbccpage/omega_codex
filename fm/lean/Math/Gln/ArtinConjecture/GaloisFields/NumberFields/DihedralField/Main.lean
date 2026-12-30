import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.RootsOfUnityOrder
set_option autoImplicit false
set_option maxHeartbeats 800000
open DworkFamily.St ArtinGalois.Data ArtinGaloisProofs.DihedralCocycleKernel

theorem ArtinGalois.AutomorphyLiftingGlobalData.r_fld_holds : ArtinGalois.AutomorphyLiftingGlobalData.R_fld := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.R_fld ArtinGalois.AutomorphyLiftingGlobalData.DihedralCocycleField
  intro _ p _ d1 d2 d3 c B hD
  have h : Coc d2 c := hD.cocycle₃
  have hcont := hD.cont
  have hatp := hD.atp
  obtain ⟨σ, hσ, hc⟩ := exists_sigma hD
  refine ⟨M0 d2 c h, σ, fun g => by rw [gal_M0 h hcont]; exact Iff.rfl, fd_M0 h hcont,
    totReal_M0 h hcont d3.ge7, hσ, hc, ?_, ?_, ?_, cmGal h hcont d3.ge7, unrIn h hcont d3.unr hatp,
    fun w hw => killsRoots d3 h hcont hatp w hw⟩
  · exact cosets h hcont hσ hc kPlus_le_k (gal_mono k_le_k' hσ)
  · rw [kPrime_sup_kPlus]
    exact cosets h hcont hσ hc kp_le_k_prime hσ
  · rw [kPrime_sup_kPlus]
    exact cycExt h hcont hσ hc

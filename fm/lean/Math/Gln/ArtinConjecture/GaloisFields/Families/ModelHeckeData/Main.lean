import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.Cocycle

set_option autoImplicit false

theorem ArtinGalois.ModelHeckePolynomial.f_R_hecke_h_holds : ArtinGalois.ModelHeckePolynomial.F_R_hecke_h := by
  unfold ArtinGalois.ModelHeckePolynomial.F_R_hecke_h ArtinGalois.J3.F_R_hecke
  intro hI hC B Δ c G Bz hF M
  have h1 := ArtinGalois.ModelHeckePolynomial.model_heckePolynomial_holds hI hC hF M
  have h2 := ArtinGalois.J3.f_R_hecke_central_holds hF M
  have h3 := ArtinGalois.ModelHeckeCocycle.f_R_hecke_psi_holds hF M
  exact ⟨h1.1, h2.1, h2.2.1, h2.2.2, h1.2.1, h1.2.2, h3.1, h3.2.1, h3.2.2⟩

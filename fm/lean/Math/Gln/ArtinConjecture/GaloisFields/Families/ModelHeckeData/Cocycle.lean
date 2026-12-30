import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.HeckeCocycle
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.CocycleConjugateInverse
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.CocycleDistinct
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.CocycleContinuity
set_option autoImplicit false

theorem ArtinGalois.ModelHeckeCocycle.f_R_hecke_psi_holds : ArtinGalois.ModelHeckeCocycle.F_R_hecke_psi := by
  unfold ArtinGalois.ModelHeckeCocycle.F_R_hecke_psi ArtinGalois.J3.F_R_hecke_ψ
  intro B Δ c G Bz _ M
  exact ⟨ArtinGaloisProofs.StabilizerConjugation₂.part1 M, ArtinGaloisProofs.StabilizerConjugation₂.part2 M, ArtinGaloisProofs.StabilizerConjugation₂.part3 M⟩

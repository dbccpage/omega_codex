import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.SphericalAndToral
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedParameter.SphericalVector
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Fam.sphGenN0_holds : ArtinGalois.Fam.SphGenN0 := by
  unfold ArtinGalois.Fam.SphGenN0
  intro a ε r hL x n σ _ hs
  obtain ⟨F, v⟩ := x
  obtain ⟨y, h0, hy⟩ := hs
  refine (ArtinGaloisProofs.UnramifiedWeilDeligneSum.unr_of_sph hL σ ⟨y, h0, fun k hk => hy k ?_⟩).1
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  exact hk

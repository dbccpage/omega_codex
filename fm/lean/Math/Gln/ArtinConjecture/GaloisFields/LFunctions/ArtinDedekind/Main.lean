import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.LFunctions.ArtinDedekind.Entireness
import Gln.ArtinConjecture.GaloisFields.LFunctions.ArtinDedekind.AllNumberFields
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.LocalConstantReductions.artinDedekindReduction_holds : ArtinGalois.LocalConstantReductions.ArtinDedekindReduction := by
  unfold ArtinGalois.LocalConstantReductions.ArtinDedekindReduction
  intro hE hM _ hQ hO _ h41
  haveI hk : NumberField (⊥ : DworkFamily.St.Fld) := { to_finiteDimensional := inferInstance }
  have hSA := h41 (⊥ : DworkFamily.St.Fld) (hQ hk)
  have hC : ArtinGaloisProofs.ArtinRepLocalWeilGroups.Core (⊥ : DworkFamily.St.Fld) := fun N ρ hc hI h1 =>
    ArtinGaloisProofs.ArtinRepLocalWeilGroups.core hE hM hO.1 (ArtinGalois.EL.weilRepFirstReduction_holds hM.llc) (ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc) hSA ρ hc hI h1
  exact ⟨ArtinGaloisProofs.ArtinRepLocalWeilGroups.artinAll hC, ArtinGaloisProofs.ArtinRepLocalWeilGroups.dedekindAll hC⟩

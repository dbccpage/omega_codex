import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Reduction
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.PrincipalUnitPowers
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.ResiduallyTrivial
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.FrobeniusPower
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.CentralHeckeEigenvalue
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Tempered
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.PrincipalRoots
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.PrincipalValues
import Gln.ArtinConjecture.GaloisFields.Parts.Rootsj
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.ResidueDegreeCoprime

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

theorem rootsStep_of_inputs (hSR : ArtinGalois.TopN.SatRec) (hLE : ArtinGalois.TopN.LocExists) : ArtinGalois.BNodes34.RootsStep := by
  unfold ArtinGalois.BNodes34.RootsStep
  exact rootsStep_of_pieces eigPow prinInj unitAt r1Facts (rootsAtY locRed psiPrin) (frobUp resDegCop)
    (temperedFrobeniusEigenvaluesNormOne_of hSR hLE)

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.ResolutionFromGeometry
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.LocalLevelFactors
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.Fam

theorem levelStabiliserTypeFPInfinity_holds : LevelStabiliserTypeFPInfinity := by
  unfold LevelStabiliserTypeFPInfinity
  intro B D n cc g _ hTF
  letI : IsTotallyComplex D.K := ArtinGaloisProofs.ArithmeticGroupTypeFP.totCx D
  have hN : 0 < D.N := (Fact.out : B.p.Prime).pos
  obtain ⟨X, -⟩ := ArtinGaloisProofs.ArithmeticGroupTypeFP.geoGL' D.K D.N (LevelSubgroup D n cc) hN (ArtinGaloisProofs.ArithmeticGroupTypeFP.productLevel_isLevel D n cc)
    (ArtinGaloisProofs.ArithmeticGroupTypeFP.neat_of_torsionFreeLocalFactor D _ hTF)
  obtain ⟨⟨Fr⟩, hcd⟩ := ArtinGaloisProofs.ArithmeticGroupTypeFP.fp_of_geo (LevelSubgroup D n cc) g X
  exact ⟨Fr, _, hcd⟩

end ArtinGalois.Fam

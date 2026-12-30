import Gln.ArtinConjecture.GaloisFields.Families.LevelComplex.Defs
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
set_option autoImplicit false
open ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelComplexHeckeMatrices

theorem doubleCosetFiniteRepresentatives_holds : DoubleCosetFiniteRepresentatives := by
  intro J D n cc hcc t
  have h := ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc
  obtain ⟨Rs, hRs, -⟩ := ArtinGalois.Fam.repsEx_holds J D (LevelSubgroup D n cc) h.2.1 h.2.2 t
  exact ⟨Rs, hRs⟩

end ArtinGaloisProofs.LevelComplexHeckeMatrices

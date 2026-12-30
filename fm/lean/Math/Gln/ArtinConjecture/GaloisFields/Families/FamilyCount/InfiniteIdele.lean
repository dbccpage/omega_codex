import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.CentralCharacterConductor
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.CentralSatakeParameters
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

section inf
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def infinitePlaceIdele₂ (w : InfinitePlace F) (e : w.Completion ≃+* ℂ) (z : ℂˣ) : (RamanujanSelberg.Ad F)ˣ :=
  Matrix.GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w e (RamanujanSelberg.blockScalarDiagonal 1 z))

theorem infinite_embedding_scalar (w : InfinitePlace F) (e : w.Completion ≃+* ℂ) (z : ℂˣ) :
    (RamanujanSelberg.infinitePlaceEmbedding w e (RamanujanSelberg.blockScalarDiagonal n z) : RamanujanSelberg.G F n) = RamanujanSelberg.blockScalarDiagonal n (infinitePlaceIdele₂ w e z) :=
  ArtinGaloisProofs.F8B_hk2.emb_dia _ z

theorem infinitePlaceIdele_val (w : InfinitePlace F) (e : w.Completion ≃+* ℂ) (z : ℂˣ) :
    ((infinitePlaceIdele₂ w e z : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F) =
      (1 + Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm ((z : ℂ) - 1)), 1 + 0) := by
  rw [infinitePlaceIdele₂, show (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w e (RamanujanSelberg.blockScalarDiagonal 1 z)) = RamanujanSelberg.emb _ (RamanujanSelberg.blockScalarDiagonal 1 z) from rfl]
  exact ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val _ z

theorem infinitePlaceIdele_change_iso (w : InfinitePlace F) (e e' : w.Completion ≃+* ℂ) (z : ℂˣ) :
    infinitePlaceIdele₂ w e z = infinitePlaceIdele₂ w e' (Units.map (e'.toRingHom.comp e.symm.toRingHom).toMonoidHom z) := by
  apply Units.ext
  rw [infinitePlaceIdele_val, infinitePlaceIdele_val]
  have h : e'.symm ((e'.toRingHom.comp e.symm.toRingHom) (z : ℂ) - 1) = e.symm ((z : ℂ) - 1) := by
    simp [map_sub, map_one]
  rw [show (((Units.map (e'.toRingHom.comp e.symm.toRingHom).toMonoidHom z : ℂˣ) : ℂ)) =
    (e'.toRingHom.comp e.symm.toRingHom) (z : ℂ) from rfl, h]

end inf

end ArtinGaloisProofs.FamilyCount

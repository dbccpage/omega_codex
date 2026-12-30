import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.WeilGroupCharacter
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterDensity.Approximation
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinGaloisProofs.WeilCharacterGlobalExtension
variable {K : Type} [Field K] [NumberField K]

abbrev jU (u : RamanujanSelberg.Pl K) (t : (u.adicCompletion K)ˣ) : WeilDeligneTheory.IdeleGroup₄ K :=
  ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding u (RamanujanSelberg.blockScalarDiagonal 1 t : GL (Fin 1) (u.adicCompletion K))))

theorem eval_localIdele_eq (u v : RamanujanSelberg.Pl K) (t : (u.adicCompletion K)ˣ) :
    ((WeilDeligneTheory.evI v (jU u t) : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      1 + (RestrictedProduct.single (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) u (t : u.adicCompletion K) v -
        RestrictedProduct.single (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) u 1 v) := by
  rw [WeilDeligneTheory.coe_ideleComponent₃]
  show ((Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding u (RamanujanSelberg.blockScalarDiagonal 1 t : GL (Fin 1) (u.adicCompletion K))) : RamanujanSelberg.Ad K)).2 v = _
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique]
  simp [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal]
  rfl

theorem evI_jU_eq_self (u : RamanujanSelberg.Pl K) (t : (u.adicCompletion K)ˣ) : WeilDeligneTheory.evI u (jU u t) = t := by
  refine Units.ext ?_
  rw [eval_localIdele_eq, RestrictedProduct.single_eq_same, RestrictedProduct.single_eq_same]
  ring

theorem eval_localIdele_of_ne₆ {u v : RamanujanSelberg.Pl K} (h : v ≠ u) (t : (u.adicCompletion K)ˣ) : WeilDeligneTheory.evI v (jU u t) = 1 := by
  refine Units.ext ?_
  rw [eval_localIdele_eq, RestrictedProduct.single_eq_of_ne _ _ h, RestrictedProduct.single_eq_of_ne _ _ h]
  simp

end ArtinGaloisProofs.WeilCharacterGlobalExtension

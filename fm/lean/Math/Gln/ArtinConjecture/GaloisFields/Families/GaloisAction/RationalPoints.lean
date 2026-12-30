import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.TransportedFunctions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.SupportRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperatorsLargeLevel
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorOnForms
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
variable {B : Base} (D : Datum B)

theorem thetaGL_involutive₂ {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (X : GL n R) :
    inverseTransposeHom₄ (inverseTransposeHom₄ X) = X := Units.ext (Matrix.transpose_transpose _)

theorem map_thetaGL_comm₂ {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (X : GL n R) : Matrix.GeneralLinearGroup.map f (inverseTransposeHom₄ X) = inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map f X) := by
  apply Units.ext
  show ((X⁻¹ : GL n R).val)ᵀ.map f = ((Matrix.GeneralLinearGroup.map f X)⁻¹ : GL n S).valᵀ
  rw [← map_inv, Matrix.transpose_map]
  rfl

theorem galois_apply_inv_apply₂ (γ : AbsGaloisRat) (x : Qb) : γ (γ⁻¹ x) = x := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem trivE_inv (γ : AbsGaloisRat) : FixesBaseFieldPointwise (B := B) γ⁻¹ ↔ FixesBaseFieldPointwise (B := B) γ := by
  unfold FixesBaseFieldPointwise
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  constructor
  · intro h
    calc γ x = γ (γ⁻¹ x) := by rw [h]
      _ = x := galois_apply_inv_apply₂ γ x
  · intro h
    calc γ⁻¹ x = γ⁻¹ (γ x) := by rw [h]
      _ = x := by simp

variable {D}
theorem mapGL_symm (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (x : FiniteAdelicGL₁₁ D) :
    Matrix.GeneralLinearGroup.map (a : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K) (Matrix.GeneralLinearGroup.map (a.symm : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K) x) = x :=
  Units.ext (Matrix.ext fun i j => by show a (a.symm _) = _; exact a.apply_symm_apply _)

theorem mapGL_symm' (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (x : FiniteAdelicGL₁₁ D) :
    Matrix.GeneralLinearGroup.map (a.symm : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K) (Matrix.GeneralLinearGroup.map (a : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K) x) = x :=
  Units.ext (Matrix.ext fun i j => by show a.symm (a _) = _; exact a.symm_apply_apply _)

theorem gA_gA_symm_apply (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (γ : AbsGaloisRat) (x : FiniteAdelicGL₁₁ D) :
    gA D a γ (gA D a.symm γ x) = x := by
  unfold gA
  split_ifs with h
  · exact mapGL_symm a x
  · simp only [MonoidHom.comp_apply]
    rw [map_thetaGL_comm₂, thetaGL_involutive₂, mapGL_symm]

theorem gA_symm_gA_apply (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (γ : AbsGaloisRat) (x : FiniteAdelicGL₁₁ D) :
    gA D a.symm γ (gA D a γ x) = x := by
  unfold gA
  split_ifs with h
  · exact mapGL_symm' a x
  · simp only [MonoidHom.comp_apply]
    rw [map_thetaGL_comm₂, thetaGL_involutive₂, mapGL_symm']

theorem gRes_gRes_inv (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹) (y : D.K) :
    gRes D γ hγ (gRes D γ⁻¹ hγ' y) = y := Subtype.ext (galois_apply_inv_apply₂ γ _)

theorem map_rationalEmbedding_map_galois_inv (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (γ : AbsGaloisRat) (hγ : GalK D γ)
    (hγ' : GalK D γ⁻¹) (ha : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x))
    (k : GL (Fin D.N) D.K) :
    Matrix.GeneralLinearGroup.map (a : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K) (iK D (Matrix.GeneralLinearGroup.map (gRes D γ⁻¹ hγ') k)) = iK D k :=
  Units.ext (Matrix.ext fun i j => by
    show a (algebraMap D.K _ (gRes D γ⁻¹ hγ' (k.val i j))) = algebraMap D.K _ (k.val i j)
    rw [ha, gRes_gRes_inv])

theorem adelicGalois_rationalEmbedding_galois_inv (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (γ : AbsGaloisRat) (hγ : GalK D γ)
    (hγ' : GalK D γ⁻¹) (ha : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x))
    (k : GL (Fin D.N) D.K) : gA D a γ (iK D (gK D γ⁻¹ hγ' k)) = iK D k := by
  unfold gA gK
  rw [trivE_inv]
  split_ifs with h
  · exact map_rationalEmbedding_map_galois_inv a γ hγ hγ' ha k
  · simp only [MonoidHom.comp_apply]
    unfold iK
    rw [map_thetaGL_comm₂, map_thetaGL_comm₂, thetaGL_involutive₂]
    exact map_rationalEmbedding_map_galois_inv a γ hγ hγ' ha k

end ArtinGaloisProofs.GaloisOperatorOnForms

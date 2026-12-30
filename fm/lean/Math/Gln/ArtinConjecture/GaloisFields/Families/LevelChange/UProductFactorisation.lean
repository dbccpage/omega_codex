import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.UProductLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusion
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry ArtinGaloisProofs.OperatorSupportExpansion

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

structure UProductDescentData (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) where
  πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K
  hπU : ∀ w, IsUnif (D := D) (πU w)
  ψU' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1))
  hψ : ∀ w, IsUpOperator D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU' w)
  Fd : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)
  hlast : ∀ a, ∃ G0, Fd = G0 ≫ ψU' a
  l : List {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}
  hl : ∀ a, a ∈ l

variable {hop : OpHyp D c W0 n 𝔞 cc} {hop' : OpHyp D c W0 n 𝔞 (cc + 1)}

def rhoL (R : UProductDescentData hop hop') :
    Fu D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) where
  toFun f := ⟨(R.Fd.hom.toLinearMap f).1, fun u g =>
    inv_all hop hop' R.πU R.hπU R.ψU' R.hψ R.Fd R.hlast R.l R.hl f u.1 u.2 g⟩
  map_add' f f' := Subtype.ext (by
    show (R.Fd.hom.toLinearMap (f + f')).1 = _
    rw [map_add]; rfl)
  map_smul' r f := Subtype.ext (by
    show (R.Fd.hom.toLinearMap (r • f)).1 = _
    rw [map_smul]; rfl)

def uProductDescentHom (R : UProductDescentData hop hop') : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 cc :=
  Rep.ofHom
    { toLinearMap := rhoL R
      isIntertwining' := fun γ => by
        apply LinearMap.ext; intro f; apply Subtype.ext; funext g
        have := LinearMap.congr_fun (R.Fd.hom.isIntertwining' γ) f
        exact congrArg (fun x => (x : Fu D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1))).1 g) this }

lemma rho_incl (R : UProductDescentData hop hop') : uProductDescentHom R ≫ incl hop hop' = R.Fd := by
  apply Rep.hom_ext
  ext f g
  rfl

lemma rho_comm (R : UProductDescentData hop hop') {X : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc} {X' : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)}
    (hX : X ≫ incl hop hop' = incl hop hop' ≫ X') (hF : X' ≫ R.Fd = R.Fd ≫ X') :
    X' ≫ uProductDescentHom R = uProductDescentHom R ≫ X := by
  apply incl_cancel hop hop'
  rw [Category.assoc, rho_incl, Category.assoc, hX, ← Category.assoc, rho_incl, hF]

end ArtinGaloisProofs.LevelInclusion

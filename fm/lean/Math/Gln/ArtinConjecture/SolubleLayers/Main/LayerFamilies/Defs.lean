import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}

variable (G) in
structure Link {D : D.Fields B.p} (Y : ArtinSoluble.D.Fam D) where
  e : G.fam.TT ≃+* Y.𝕋
  eW : G.fam.HeckeRingScalarExtension ≃+* Y.𝕋W
  eO : c.O ≃+* Y.O
  toW : ∀ t, eW (G.fam.toW t) = algebraMap _ _ (e t)
  ofO : ∀ o, e (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ (algebraMap c.O _ o)) = algebraMap _ _ (eO o)
  algebraMapIntegersEquiv : ∀ o, algebraMap _ (Qp B.p) (eO o) = o

variable (G G') in
structure IsLinearExtensionOverW (f : G'.fam.TT →+* G.fam.TT) (j : G'.fam.HeckeRingScalarExtension →+* G.fam.HeckeRingScalarExtension) : Prop where
  toW : ∀ t, j (G'.fam.toW t) = G.fam.toW (f t)
  const : ∀ w : c.WW, j (G'.fam.sW (algebraMap _ _ w)) = G.fam.sW (algebraMap _ _ w)

def Free (F : Z.Flip Bz) (D : Datum B) : Prop :=
  ∀ v ∈ F.mixed, ∀ u : RamanujanSelberg.Pl D.F, v.ideal.under _ = u.asIdeal → u ∉ D.P ∧ ¬ D.nn ≤ u.asIdeal

structure AuxiliaryFamilyStatements : Prop where
  ins : ArtinGalois.Fam.AutomorphicInputs
  rings : ArtinGalois.Fam.CoefficientRingProperties
  weights : ArtinGalois.Fam.WeightRingProperties
  fake : ArtinGalois.Fam.FamilyThroughAnchorTheorems
  seed : ArtinGalois.Fam.TwistedFormsAreAnchors
  frob : ArtinGalois.Fam.F8_cen.Frob

end ArtinSoluble.Main.LayerFamilies

import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.DerivedCategory
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.ChangeOfRing
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.IntegralDefs
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

variable {p m : ℕ} {I : Type} [SmallCategory I] {X : Cx p I}

def Cellular (A : I ⥤ GSp) : Prop := ∀ m, (stableChainComplex m A).Free

def redFn (σ : ZMod m →+* ZMod p) (A : I ⥤ GSp) (i : I) : (stableChainComplex m A).M i →+ (stableChainComplex p A).M i :=
  DirectSum.toAddMonoid (β := fun n => ((ch (ZMod m)).obj (A.obj i)).X n) fun n =>
    (Tot.of ((ch (ZMod p)).obj (A.obj i)) n).toAddMonoidHom.comp (linCoef σ ((flatResolution.obj (A.obj i)).obj (.op ⟨n⟩))).toAddMonoidHom

def GLifts (a : GammaLift X) (E : Cx m I) (N : Cx p I) (r : ∀ i, E.M i →+ N.M i) (f : ∀ i, X.M i → N.M i) : Prop :=
  ∀ (σ : ZMod m →+* ZMod p) (A : I ⥤ GSp), Cellular A → ∀ t, GSph (.self p A) a 0 t →
    ∃ g, SphereSpectrum.Pat.IsOver (stableChainComplex m A) E g ∧ ∀ i x, r i (g i x) = f i (t i (redFn σ A i x))

structure GammaIntegralModel {j : ℕ} (a : GammaLift X) (E : Cx (p ^ j) I) (N : Cx p I) (r : ∀ i, E.M i →+ N.M i) (f : ∀ i, X.M i → N.M i) : Prop where
  isRed : SphereSpectrum.Pat.IsRed E N r
  isMap : IsMap (𝟭 I) X N 0 f
  lifts : GLifts a E N r f

end ArtinAllFields.GammaSpaceModel

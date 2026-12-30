import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AuxiliaryFamilyProperties
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LevelComparison
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies

variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0)
  {B : Z.Base J.p} {L : LimitField J.p} (fits : B.Fits) (hL : ∀ g, g ∈ L ↔ toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup)
include fits hL

theorem FamilyThroughAnchor.exists_family : ∃ X : Z.Family B L 𝓕.HeckeRingScalarExtension, X.IsClassicalPointFamily 𝓕 :=
  (famF J B D c 𝔊 φ0 𝓕 L ⟨fits.ι, fits.E⟩ hL).imp fun _ h => ⟨h.pts, h.rank, h.forms, h.old, h.level⟩

theorem FamilyThroughAnchor.interpolates {X : Z.Family B L 𝓕.HeckeRingScalarExtension} (h : X.IsClassicalPointFamily 𝓕) {w} (wt : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, ∀ g, (X.π x m).wt g = w) :
    Fam.Interpolates w X := by
  have := X.isLocalRing
  refine interpolates_of_patched (family_through_point_holds J B D c 𝔊 φ0 𝓕 L ⟨fits.ι, fits.E⟩ hL X ⟨h.pts, h.rank, h.forms, h.old, h.level⟩).1 ?_
  by_contra n
  exact one_ne_zero (X.dense 1 fun x m => (n ⟨x, m, wt x m⟩).elim)

end ArtinSoluble.L.PatchedFamilies

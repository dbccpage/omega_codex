import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LiftOperations
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.ModelOperations
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.KanExtension
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.Pat.Ops
open Ch FreeDiagramCells
open ArtinAllFields.GammaSpaceModel
variable {p : ℕ} [Fact p.Prime]

theorem basic_dataOf {t w} (h : @Stable p (dataOf (p := p) @t @w)) (J : Type) [SmallCategory J] : @Basic p J _ (dataOf (p := p) @t @w) :=
  letI := dataOf (p := p) @t @w
  basic (fun a => a.cls) (fun _ => Quot.mk_surjective) fun a b f => gammaSpherical_iff_spherical (a := a) (b := b) f

theorem stableOps_dataOf {t w} (h : @Stable p (dataOf (p := p) @t @w)) : @StableOps p (dataOf (p := p) @t @w) :=
  letI := dataOf (p := p) @t @w
  stableOps (basic_dataOf h)

end ArtinAllFields.SphereSpectrum.Pat.Ops

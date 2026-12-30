import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DeepPrimeCount.Main
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DeepPrimeRoots.Main
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}
variable (ok : Ok n b S) (h : IsFree J z) (h0 : I0 n b S ≤ z.ker)
include ok h h0

theorem IsFree.deep (hz : expectedDimension n S ≤ z.dim + 1) : (∀ w ∈ J, z.pt.Indep w) ∨
    z.dim + 1 = expectedDimension n S ∧ ∃ v ∈ J, Deep v ∧ (∀ w ∈ J, w ≠ v → z.pt.Indep w) ∧ ∃ i l, i < l ∧ z.pt.OnlyRel v i l ∧ z.pt.Jordan v i := ArtinAllFieldsProofs.YDeep1.deep ok h h0 hz

theorem IsFree.deep_root (α : Root F n) (hα : (upt n b S).rootIdeal α ≤ z.ker)
    (hz : expectedDimension n S ≤ z.dim + (α.v.place.locDeg F.G + 1)) : ∀ w ∈ J, w ≠ α.v → z.pt.Indep w :=
  ArtinAllFieldsProofs.YDeep2.deep_root ok h h0 α hα hz

end ArtinAllFields.Gal

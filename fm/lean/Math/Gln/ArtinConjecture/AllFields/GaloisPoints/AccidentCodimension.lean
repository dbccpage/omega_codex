import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
import Gln.ArtinConjecture.AllFields.GaloisPoints.MovingCoincidences
import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.IndependentCoincidences
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} (h : F.IsBase (n + 1) b.A)
include h

theorem eventually_dim_add_le_expectedDimension {r : ℕ} (hr : r ≤ 10) :
    ∀ᶠ T in big F, ∀ z : Point (Y n b T), I0 n b T ≤ z.ker → n + r ≤ z.coranks → z.dim + r ≤ expectedDimension n T := GaloisCoincidences.eventually_dim_add_le_of_coranks h hr

theorem collision_eventually_dim_add_two_le_of_frobenius_eq {w : F.Prime} (hw : Deep w) {i l : Fin (n + 1)} (ne : i ≠ l) :
    ∀ᶠ T in big F, w ∈ T.primes → ∀ z : Point (Y n b T), I0 n b T ≤ z.ker → z.pt.χ i (frob w) = z.pt.χ l (frob w) →
      n + 1 ≤ z.coranks → z.dim + 2 ≤ expectedDimension n T := GaloisCoincidences.collision h hw ne

end ArtinAllFields.Gal

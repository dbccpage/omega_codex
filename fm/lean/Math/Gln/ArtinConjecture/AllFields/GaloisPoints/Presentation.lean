import Gln.ArtinConjecture.AllFields.GaloisPoints.Properties
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Main
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

theorem Ok.isCut (h : Ok n b S) : IsCut p (⊥ : Ideal (Y n b S)) (expectedDimension n S + n) := by
  simpa using Pres.isCut_roots h (mem_wildLev.1 ((wildLev F).prime_mem_primes.2 E.v_mem)) (Rs := ∅) (d := expectedDimension n S + n) (by simp) (by simp)
theorem Ok.isCut_root (h : Ok n b S) (α : Root F n) :
    IsCut p ((upt n b S).rootIdeal α) (expectedDimension n S - (α.v.place.locDeg F.G + 1) + n) := by
  have : F.d < expectedDimension n S := by unfold expectedDimension; ring_nf; omega
  have := h.base.deg_le _ α.wild
  rw [← Finset.iSup_singleton α (upt n b S).rootIdeal]
  exact Pres.isCut_roots h α.wild (by simp) (by rw [Finset.card_singleton]; omega)

end ArtinAllFields.Gal

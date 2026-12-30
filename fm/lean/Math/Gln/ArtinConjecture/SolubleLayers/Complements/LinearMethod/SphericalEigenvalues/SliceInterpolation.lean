import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.SpectralAnalyticity
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies
open Filter Matrix ArtinGalois.Z Ultra
open ArtinSoluble.Z.K (Witt)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p}

namespace Spectral

variable {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx} {f : Z.Form → ℂ_[p]}

theorem eigenspace_eq_and_occurs_of_same {B : Base p} [Fam.IsIso B] {G : Geo B.toZ star Mx} {D : Lev G} {y π π'} (o : D.OccursInComplex (.id ℂ_[p]) y π) (s : ArtinGalois.ZZ.Same π π') :
    D.E (.id _) y π' = D.E (.id _) y π ∧ D.OccursInComplex (.id _) y π' := by
  obtain ⟨pt, ⟨⟨g, n, w⟩, u⟩, x⟩ := o
  obtain ⟨a, b, c⟩ := Fam.Partner.locWell.2.2.2 π π' 1 (Fam.Aut.tc (g.le.trans G.le)) s
  simp only [one_smul, mul_one] at a c
  have E : D.E (.id _) y π' = D.E (.id _) y π := by simp only [Lev.E, Eig, b, Z.Form.H, (c _).1]
  exact ⟨E, pt, ⟨⟨Eq.trans (Subgroup.ext fun x => by simpa using s.1 x) g, b.trans n, fun g => (a g).trans (w g)⟩, fun v m => (c v).2.2.2.2 (u v m)⟩, E ▸ x⟩

end Spectral

variable {L : LimitField p} {A : Type} [CommRing A] {w : Finset ℤ}

open Spectral

theorem interpolates_of_sliced {B : Base p} [Fam.IsIso B] {X : Z.Family B.toZ L A} (z : ArtinGalois.ZZ.ScalarTowerHidaElementExists) (h : ArtinGalois.ZZ.Sliced X)
    (wt : ∃ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, ∀ g, (X.π x m).wt g = w) : Fam.Interpolates w X := by
  intro S H S' f l k hH s sp
  obtain ⟨x, mx, wt⟩ := wt
  obtain ⟨c⟩ := h false S _ S' _ l k (X.field x mx) s (modulus X mx l s)
  have : ∀ᶠ m in NatHyperfilter, ∃ a : ∀ i, (c.H m i).Λ, ∀ i, ∀ y ∈ (c.H m i).pts, ∀ π, ArtinGalois.ZZ.Same ((c.H m i).π y) π → y (a i) = f m π := by
    filter_upwards [sp, c.mem x mx, hH.unique (X.field x mx), c.mod, wt] with m a b g d e
    obtain ⟨e, sc, he⟩ := exists_scalar (c.tow m) fun j => Spectral.apply a (eigenspace_eq_and_occurs_of_same ((c.H m _).occ _ b.1) b.2).2.2.1 g d.1 e _
    choose a ha using fun i => z p _ _ _ _ _ (c.H m i) e sc
    refine ⟨a, fun i y my π s => ?_⟩
    obtain ⟨E, o⟩ := eigenspace_eq_and_occurs_of_same ((c.H m i).occ y my) s
    exact acts_unique o (by rw [Lev.Acts, E]; exact ha i y my) ((he _).2 _ _ o)
  obtain ⟨a, ha⟩ := Filter.skolem.1 this
  exact (c.f5 a).imp fun b h x mx => (h x mx).congr ((ha.and (c.mem x mx)).mono fun _ h => h.1 _ _ h.2.1 _ h.2.2)

end ArtinSoluble.L.PatchedFamilies

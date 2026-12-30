import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DecompositionGroups.AbelianProPQuotient
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DecompositionGroups.FreeCocycleValues
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime}

structure LocBasis (v : F.Prime) where
  s : Dec v
  g : Fin (v.place.locDeg F.G + 1) → Dec v
  l : Fin (v.place.locDeg F.G + 1) → Dec v →ₜ* Multiplicative ℤ_[p]
  dual : ∀ i j, l i (g j) = .ofAdd (if i = j then 1 else 0)
  tors : ∀ h : Dec v, ↑h ∈ Tors v ↔ ∀ i, l i h = 1
  s_mem : ↑s ∈ Tors v
  s_class : ∃ c : Dec v →ₜ* Multiplicative (ZMod p), c s = .ofAdd 1 ∧ ∀ i, c (g i) = 1
  witness : F.σ (g 0) ≠ 0
  eps : ∀ i ≠ 0, F.ε (g i) = 1
  gen : ∀ (H : Type) [Group H] (f : Dec v →* H), IsLocallyConstant f → IsPGroup p f.range →
    f.range = Subgroup.closure (insert (f s) (Set.range (f ∘ g)))

theorem nonempty_locBasis (hF : F.F1) (hv : Wild v) : Nonempty (LocBasis v) := by
  obtain ⟨s, g, l, dual, tors, s_mem, s_class, witness, eps, gen⟩ := ArtinAllFieldsProofs.YLocal.exists_basis hF hv
  exact ⟨⟨s, g, l, dual, tors, s_mem, s_class, witness, eps, gen⟩⟩

theorem LocBasis.free_or_small (B : LocBasis v) (hv : Wild v) (J : Finset (Fin (v.place.locDeg F.G + 1)))
    {A : Type} [CommRing A] [IsCNL A] (z : Point A) (hp : (p : A) ∈ z.ker) (α : Dec v →* A) (hc : IsCont A α)
    (h1 : ∀ g, α g - 1 ∈ maximalIdeal A) (ht : α B.s = 1) :
    (∀ c : Fin (v.place.locDeg F.G + 1) → z.k, ∃ h : Dec v → z.k, IsCont A h ∧
      (∀ g g', h (g * g') = h g + z.f (α g) * h g') ∧ ∀ i ∈ J, h (B.g i) = c i) ∨
    ∃ s : Finset A, s.card ≤ J.card ∧ Der z.f (z.ker ∪ s) ≤ Der z.f (Set.range α) :=
  ArtinAllFieldsProofs.YLocal.free_or_small hv B.s B.g B.l B.dual ((B.tors B.s).1 B.s_mem) B.gen J z hp α hc h1 ht

end ArtinAllFields.Gal

import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.CocycleCorners.LocalPairingSum
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A k ι : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]
  [Fintype ι] [DecidableEq ι] {S : F.Lev} {ρ : MatRep F.G ι k}
open Matrix

theorem exists_cochain (hF : F.F1) (hS : S.L1) (hp : (p : A) ∈ nonunits A) {X : Type} [AddCommGroup X] [Module A X]
    (f : F.G → F.G → X) (hc : IsCont A (Function.uncurry f)) (h2 : ∀ g h l, f g h + f (g * h) l = f h l + f g (h * l))
    (hu : ∀ g, ∀ h ∈ inertiaOff F.G S.set, f g h = 0 ∧ f h g = 0)
    (hl : ∀ v ∈ S.primes, ∃ e : Dec v → X, IsCont A e ∧ ∀ g h : Dec v, e (g * h) = e g + e h + f g h) :
    ∃ e : F.G → X, IsCont A e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧ ∀ g h, e (g * h) = e g + e h + f g h :=
  ArtinAllFieldsProofs.YCorner.exists_cochain hF hS hp f hc h2 hu hl

theorem tate_eq_dual (hp : (p : A) ∈ nonunits A) (ρ : MatRep F.G ι k) : ρ.tate A = ρ.dual :=
  ArtinAllFieldsProofs.YCorner.tate_eq_dual' hp ρ

variable (hρ : ρ.IsRep A S.set) {b c : F.G → ι → k} (hb : b ∈ ρ.cocycles A S.set) (hc : c ∈ ρ.dual.cocycles A S.set)
include hρ hb hc

theorem exists_corner (hF : F.F1) (hS : S.L1) (h : ∀ v ∈ S.primes, pairAt A b c v = 0) : ∃ e, IsCorner A S b c e :=
  ArtinAllFieldsProofs.YCorner.exists_corner' hρ hb hc hF hS h

theorem sum_pair_lift {e} (he : IsCorner A S b c e) : ∃ u : ℤˣ, ∀ (Q : Finset F.Prime) (ξ : F.G → k) (b' : F.G → ι → k),
    (∀ w ∈ Q, Fresh w S ∧ (ρ (frob w) - 1).det ≠ 0) → (∀ g h, ξ (g * h) = ξ g + ξ h) → IsCont A ξ →
    (∀ v ∈ S.primes, ∀ g ∈ Dec v, ξ g = 0) → IsLift A ρ b ξ (S.primes ∪ Q : Finset F.Prime) b' →
    ∑ v ∈ S.primes, pairAt A b' c v = u • ∑ w ∈ Q, ξ (tau w) * theta ρ b c e (frob w) :=
  ArtinAllFieldsProofs.YCorner.sum_pair_lift' hρ hb hc he

end ArtinAllFields.Gal

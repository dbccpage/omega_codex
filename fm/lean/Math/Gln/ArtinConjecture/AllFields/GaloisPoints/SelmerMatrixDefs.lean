import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A ι m m' : Type} [CommRing A]
  [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype m']
open Matrix

variable (S) in
def ArrowsBy (ρ : MatRep F.G ι A) (side : Bool) (B : Matrix m m A) (u : F.G → Matrix ι m A) (s : F.Prime → Matrix ι m A) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra A R],
    (∀ x : m → R, mvec B x = 0 → IsArrow A S (ρ.base R) (fun g => mvec (u g) x) (fun v => mvec (s v) x) side) ∧
    ∀ b s', IsArrow A S (ρ.base R) b s' side → ∃! x : (m → R) × (ι → R), mvec B x.1 = 0 ∧
      (∀ g, b g = mvec (u g) x.1 + (ρ.base R g *ᵥ x.2 - x.2)) ∧ ∀ v ∈ S.primes, up v = side → s' v = mvec (s v) x.1 + x.2

end ArtinAllFields.Gal

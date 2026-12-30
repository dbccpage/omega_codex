import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs

noncomputable section

namespace ArtinSoluble

variable {p : ℕ} {K L : Subgroup (𝔾 p)}

def inertiaOff (K : Subgroup (𝔾 p)) (S : Set (Place p)) : Set K := {g | ∃ w ∉ S, (g : 𝔾 p) ∈ w.I}

open Classical in
def epsChar [Fact p.Prime] (K : Subgroup (𝔾 p)) (A R : Type) [CommRing A] [CommRing R] [Algebra A R] : K →* Rˣ :=
  if h : Nonempty (ℤ_[p] →+* A) then
    (Units.map ((algebraMap A R).comp h.some).toMonoidHom).comp ((eps p).toMonoidHom.comp K.subtype) else 1

namespace MatRep

variable (A : Type) {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing R] [Algebra A R]
  (ρ : MatRep K ι R)

structure IsRep (S : Set (Place p)) : Prop where
  p_mem : (p : A) ∈ nonunits A
  cont : ρ.Cont A
  unr : ∀ g ∈ inertiaOff K S, ρ g = 1

abbrev res (h : L ≤ K) : MatRep L ι R := ρ.pull (Subgroup.inclusion h)

abbrev conj (g : 𝔾 p) (h : ∀ x ∈ L, g * x * g⁻¹ ∈ K) : MatRep L ι R :=
  ρ.pull (((MulAut.conj g).toMonoidHom.comp L.subtype).codRestrict K fun x => h x x.2)

def tate [Fact p.Prime] : MatRep K ι R := ρ.dual.twist (epsChar K A R)

variable (E : ImagQuad p) (S Z : Set (Place p))

abbrev cocycles : Submodule R (K → ι → R) := contCocycles A ρ.lin (inertiaOff K S)

abbrev selmerCocyclesTrivialOn : Submodule R (K → ι → R) := ρ.cocycles A S ⊓ trivialOn ρ.lin Z

abbrev SelmerClasses : Submodule R ((K → ι → R) ⧸ LinearMap.range (cobd ρ.lin)) := classes ρ.lin (ρ.selmerCocyclesTrivialOn A S Z)

abbrev Z1 : Families A R K ι := ρ.cocycleFam A (inertiaOff K S)

abbrev H1 : Families A R (Place p × Place p) ι := ρ.symbolFam A (inertiaOff K S) Z

abbrev selmerDetIdeal : Ideal R := ρ.symbolIdeal A (inertiaOff K S) Z

def selmerDetGenerator : R := Classical.epsilon fun ξ => ρ.selmerDetIdeal A S Z = Ideal.span {ξ}

abbrev SelmerDeterminant : R := ρ.selmerDetGenerator A S (S \ E.P)

abbrev XiTilde : R := ρ.selmerDetGenerator A S E.ConjugatePlaces

end MatRep

structure IsBalanced (E : ImagQuad p) (K : LimitField p) (S Z : Set (Place p)) : Prop where
  le : K ≤ E.E
  level : IsLevel K S
  stable : IsStable K Z
  lower : E.ConjugatePlaces ⊆ Z
  upper : Z ⊆ S \ E.P

end ArtinSoluble

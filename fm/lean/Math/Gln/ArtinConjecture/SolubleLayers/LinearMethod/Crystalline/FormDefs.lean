import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.SelmerConditions.Basic
noncomputable section
namespace ArtinSoluble.L.Crys
open Lines Tate
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R ν σ ι : Type} [CommRing R] [Fintype ν] [DecidableEq ν]
  [Fintype ι] [DecidableEq ι]

def minors (Q : ι → Marked p) (ℓ : ι → ν → R) (h : ι → K.toSubgroup → ν → R) (J : Finset ι) : R :=
  (Matrix.of fun i j => sf K.toSubgroup Q ℓ (h j) (Charts.sel J i)).det

def Tied (A : Type) [CommRing A] [Algebra A R] (ρ : MatRep K.toSubgroup ν R) (S : Set (Place p)) (v : σ → Place p) {r : ℕ}
    (x : Fin r → ∀ i, Loc K.toSubgroup (v i) → ν → R) (Q : ι → Marked p) (ℓ : ι → ν → R) (d : Finset ι → R) : Prop :=
  ∃ (u : R) (h : ι → K.toSubgroup → ν → R), (∀ i, h i ∈ ρ.cocycles A (S ∪ primes K Q)) ∧
    (∀ i, D.Cond.locs v (h i) ∈ D.Cond.Bd ρ v ⊔ Submodule.span R (Set.range x)) ∧ ∀ J, d J = u * minors Q ℓ h J

end ArtinSoluble.L.Crys

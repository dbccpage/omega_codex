import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.MatrixLines
import Gln.ArtinConjecture.SolubleLayers.Algebra.LinearAlgebra.GaloisMatrix

noncomputable section

namespace ArtinSoluble
open Matrix

variable {p : ℕ} {ι ν R : Type} [Fintype ν] [CommRing R]

namespace Lines

variable (K : Subgroup (𝔾 p)) (Q : ι → Marked p) (ℓ : ι → ν → R)

open Classical in
def inK (g : 𝔾 p) : K := if h : g ∈ K then ⟨g, h⟩ else 1

variable {K} in
theorem inK_of_mem {g : 𝔾 p} (h : g ∈ K) : inK K g = ⟨g, h⟩ := dif_pos h

@[simp] theorem inK_coe (g : K) : inK K g = g := dif_pos g.2

abbrev primes : Set (Place p) := ⋃ i, (Q i).w.prime K

def sf : (K → ν → R) →ₗ[R] ι ⊕ ι → R where
  toFun h := Sum.elim (fun i => ℓ i ⬝ᵥ h (inK K (Q i).τ)) fun i => ℓ i ⬝ᵥ h (inK K (Q i).φ)
  map_add' _ _ := by ext (i | i) <;> simp
  map_smul' _ _ := by ext (i | i) <;> simp

@[simp] theorem sf_inl_eq_dotProduct (h : K → ν → R) (i : ι) : sf K Q ℓ h (.inl i) = ℓ i ⬝ᵥ h (inK K (Q i).τ) := rfl
@[simp] theorem sf_inr_eq_dotProduct (h : K → ν → R) (i : ι) : sf K Q ℓ h (.inr i) = ℓ i ⬝ᵥ h (inK K (Q i).φ) := rfl

def singularFiniteMatrix {n : Type} (u : K → Matrix ν n R) : Matrix (ι ⊕ ι) n R := Matrix.of fun k j => sf K Q ℓ (fun g i => u g i j) k

structure IsNew [Fact p.Prime] (S : Set (Place p)) (Q : ι → Marked p) : Prop where
  deep : ∀ i, (Q i).IsDeep K
  not_mem : ∀ i, (Q i).w ∉ S
  inj : ∀ i j, ∀ g ∈ K, g • (Q i).w = (Q j).w → i = j

end Lines

namespace MatRep
open Lines

variable [DecidableEq ν] (A : Type) [CommRing A] [Algebra A R]

structure Lined [Fact p.Prime] {K : LimitField p} (ρ : MatRep K.toSubgroup ν R) (E : ImagQuad p) (S Z : Set (Place p))
    (Q : ι → Marked p) (ℓ : ι → ν → R) : Prop where
  odd : p ≠ 2
  bal : IsBalanced E K S Z
  rep : ρ.IsRep A S
  new : IsNew K S Q
  line : ∀ i, IsLineMat 1 (ρ (inK K (Q i).φ)) (ℓ i) 0 0

variable {K : Subgroup (𝔾 p)} (ρ : MatRep K ν R) (S Z : Set (Place p)) (Q : ι → Marked p) (ℓ : ι → ν → R)

def lineSpace : Submodule R (ι ⊕ ι → R) := (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z).map (sf K Q ℓ)

variable [Fintype ι] [DecidableEq ι]

open Classical in
def green : Matrix ι ι R := if h : ∃ G, ρ.lineSpace A S Z Q ℓ = Charts.graph ∅ G then h.choose else 0

def IsGalMat (X Y : ι → R) (M : GalMat R ι) : Prop :=
  ∃ u, Presents (ρ.H1 A (S ∪ primes K Q) Z) (fromRows M.B (M.rows X Y)) u ∧ ∃ z ∈ Z, ∃ H : Matrix (ι ⊕ ι) (Fin M.n ⊕ ι) R,
    M.C = singularFiniteMatrix K Q ℓ (fun g => u (z, g • z)) + H * fromRows M.B (M.rows X Y)

open Classical in
def galVec : (ι → ι ⊕ ι) → R := if h : ∃ M, ρ.IsGalMat A S Z Q ℓ 0 0 M then h.choose.vec else 0

end MatRep
end ArtinSoluble

import Gln.ArtinConjecture.GaloisFields.Topology.EquivariantCells.RegularTriangulation

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TSpace
open Classical

section Geo
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def OpenIn (L : List E) (x : E) : Prop :=
  ∃ w : Fin L.length → ℝ, (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧ x = ∑ k, w k • L.get k

structure StraightTri (Ω : Set E) (S : Set (List E)) : Prop where
  ne : ∀ L ∈ S, L ≠ []
  sub : ∀ L ∈ S, ∀ x ∈ L, x ∈ Ω
  indep : ∀ L ∈ S, AffineIndependent ℝ L.get
  face : ∀ L ∈ S, 2 ≤ L.length → ∀ k < L.length, L.eraseIdx k ∈ S
  cover : ∀ x ∈ Ω, ∃! L, L ∈ S ∧ OpenIn L x
  locfin : ∀ x ∈ Ω, ∃ N ∈ nhds x, {L | L ∈ S ∧ (convexHull ℝ {y | y ∈ L} ∩ N).Nonempty}.Finite

def dS {M : Type} [AddCommGroup M] (φ : List E → M) (L : List E) : M :=
  ∑ k : Fin L.length, ((-1 : ℤ) ^ k.val) • φ (L.eraseIdx k)

end Geo

def UpAcyclic : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (S : Set (List E))
    (M : Type) [AddCommGroup M], Convex ℝ Ω → StraightTri Ω S → ∀ (q : ℕ) (φ : List E → M),
    (∀ L, φ L ≠ 0 → L ∈ S ∧ L.length = q + 1) → (∀ L ∈ S, L.length = q + 2 → dS φ L = 0) →
    (q = 0 → ∃ m : M, ∀ L ∈ S, L.length = 1 → φ L = m) ∧
    (1 ≤ q → ∃ ψ : List E → M, (∀ L, ψ L ≠ 0 → L ∈ S ∧ L.length = q) ∧
      ∀ L ∈ S, L.length = q + 1 → dS ψ L = φ L)

def ComparisonOfUpAcyclic : Prop := UpAcyclic → TriCompareB

end ArtinGalois.TSpace

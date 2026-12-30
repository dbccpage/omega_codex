import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaDefs
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

section
variable {K A : Type} [Field K] [NumberField K] [Algebra k K] [CommRing A] [Algebra ℤ_[p] A] (X : Side p K)

variable (k) in
def filteredMapsVertex (v : Kx N N K) : MatrixSiteVertex k K N := (v.g, .span k (⋂ F ∈ v.fl, parab F))

def natMat (y : Mat K N N) : Mat K N N := idem X.P • (idem X.P • (y - 1) + 1)⁻¹ᵀ + idem X.Pᶜ • y

def toKer (c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A) : Ker N N K A := fun s U => integ (c (s.map (filteredMapsVertex k))) fun y =>
  if h : IsUnit (idem X.P * (y.det - 1) + 1) ∧ natMat X y ∈ U then ((eps p X.P A h.1.unit⁻¹ ^ N : Aˣ) : A) else 0
end

structure Stage.IsModulus (𝔰 : Stage Q K F) (S : Set (Pl K)) : Prop where
  finite : S.Finite
  lt : wild (p * 𝔰.j) K ⊂ S

namespace Stage.Twist
variable [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A] {𝔰 : Stage Q K F} (τ : 𝔰.Twist Λ A)

def ker (X : Side p K) (N : ℕ) [NeZero N] : Ker N N K A := toKer X (Classical.epsilon (τ.IsLift (N := N)))

def tame (x : (Af K)ˣ) : A := τ.ψ (part (wild p K)ᶜ x)

structure IsGlobal (S : Set (Pl K)) : Prop extends 𝔰.IsModulus S where
  princ : ∀ u, τ.ψ (princ u) = 1
  smooth : IsLocallyConstant τ.tame
  unram : ∀ u, IsSUnit S u → τ.ψ (part Sᶜ u) = 1

def faceUnit (a b : ℕ) [NeZero a] [NeZero b] (ω ω' : (Af K)ˣ → A) : A := integ (τ.κ a b 1) fun z => ω z.1 * ω' z.2

end ArtinAllFields.EF.Op.Stage.Twist

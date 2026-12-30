import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {G C V : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]
  [NormedAddCommGroup V] [NormedSpace C V]

variable (C) in
def hyp [Algebra (PadicAlgCl p) C] (π : Kˣ →ₜ* G) (T : Finset (Emb p K)) (m : Emb p K → ℤ) : Set (Chars G C) := {χ | ∀ σ ∈ T, wt (χ.comp π) σ = (m σ : C)}

def HolOn (X : Set (Chars G C)) (f : Chars G C → V) : Prop := ∀ U ⊆ X, Chars.Affinoid U → Chars.Approx U f

def expChar (d : G → C) : Chars G C := Classical.epsilon fun χ : Chars G C => ∀ g, (χ g : C) = NormedSpace.exp (d g)

variable (C) in
def farOn [Algebra ℂ_[p] C] {E : Edge p G} (𝔈 : Curve p) (S : Vec.Site K E) (s : Bool) (b : ℤ) : Filter (Vec.Pt K × Chars G C) :=
  S.far 𝔈 C ⊓ 𝓟 {y | y.1.η = 1 ∧ ∀ σ ∈ cmType K s, b ≤ integerWeights y.1.χ σ}

def Faithful (π : Kˣ →ₜ* G) : Prop := ∀ u : Kˣ, ‖(u : K)‖ = 1 → π u = 1 → IsOfFinOrder u

structure IsAlone {E : Edge p G} (S : Vec.Site K E) : Prop where
  inj : Faithful S.π
  onto : ∀ g ∈ E.D, ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ S.π u = g

end ArtinAllFields.EF.An

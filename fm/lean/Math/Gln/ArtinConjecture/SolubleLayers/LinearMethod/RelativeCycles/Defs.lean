import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.SimplicialApproximation
import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.OrderedFan
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
namespace ArtinSoluble.L.FE
open Filter Topology ArtinGalois.Z
open scoped Classical
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (c : ℝ) {A : Type} [AddCommGroup A]

abbrev Simplex₂ : Type := Fin (Fintype.card X.ι) → X.Z

def Ok (s : List X.Z) : Prop := ∃ b, ∀ z ∈ s, z.1 ∈ X.cone ∧ z.2 = b

structure Rel (f : List X.Z → A) : Prop where
  inv : ∀ g s, f (s.map (X.vertexAction₂ g)) = f s
  bdc : ∀ s, Ok X s → X.Bdc c s.toFinset → f s = 0

structure Adm (f : List X.Z → A) : Prop extends Rel X c f where
  coboundaryEqZero : ∀ s, Ok X s → s.length = Fintype.card X.ι + 1 → cob f s = 0

def Alt (f : List X.Z → A) : Prop := ∀ σ : Simplex₂ X, Ok X (.ofFn σ) → (¬ σ.Injective → f (.ofFn σ) = 0) ∧
  ∀ π : Equiv.Perm _, f (.ofFn (σ ∘ π)) = (π.sign : ℤ) • f (.ofFn σ)

variable {X} in
def ev (D : Simplex₂ X →₀ ℤ) (f : List X.Z → A) : A := ∑ σ ∈ D.support, D σ • f (.ofFn σ)

structure Cyc (D : Simplex₂ X →₀ ℤ) : Prop where
  ok : ∀ σ ∈ D.support, Ok X (.ofFn σ)
  stokes : ∀ {A : Type} [AddCommGroup A] {h : List X.Z → A}, Rel X c h → ev D (cob h) = 0

structure Tri (o : Fin (Fintype.card X.ι) ≃ X.ι) (T : Set (Simplex₂ X)) : Prop where
  inv : ∀ g, ∀ σ ∈ T, ArtinGalois.SmallTriangulationOrientation.tr X g σ ∈ T
  ok : ∀ σ ∈ T, Ok X (.ofFn σ)
  ne : ∀ σ ∈ T, X.orient o σ ≠ 0
  disj : ∀ σ ∈ T, ∀ σ' ∈ T, X.tag σ = X.tag σ' → (X.openSimplexCone σ ∩ X.openSimplexCone σ').Nonempty → σ = σ'

structure Test (f : X.Z → ℂ) : Prop where
  cont : ∀ a, ContinuousOn (fun y => f (y, a)) X.cone
  inv : ∀ g z, f (X.vertexAction₂ g z) = f z
  short : ∀ z, X.Short c z → f z = 0

end ArtinSoluble.L.FE

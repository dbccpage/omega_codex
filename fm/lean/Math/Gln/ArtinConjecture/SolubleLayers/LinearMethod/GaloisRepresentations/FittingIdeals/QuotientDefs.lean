import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.FittingIdealRelations
noncomputable section
namespace ArtinSoluble.L.Rep
variable {p : ℕ} {K : Subgroup (𝔾 p)} {C ι ν : Type} [CommRing C] [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

def FittLe (N : Submodule C (ι → C)) (k : ℕ) (I : Ideal C) : Prop :=
  ∀ (t : Fin k → ι → C) (M : Matrix ι ι C), (∀ i, M i ∈ N ⊔ .span C (.range t)) → M.det ∈ I

variable (A : Type) [CommRing A] [Algebra A C] (W : MatRep K ν C) (S : Set (Place p))

def Realises (N N' : Submodule C (ι → C)) : Prop :=
  ∃ h ∈ W.Z1 A S ((ι → C) ⧸ N), ∀ (E : Type) [AddCommGroup E] [Module C E] (φ : (ι → C) ⧸ N →ₗ[C] E),
    ((fun g i => φ (h g i)) ∈ LinearMap.range (cobd (W.tensor E)) → φ = 0) ∧
    ((∀ v ∈ N', φ (N.mkQ v) = 0) → (fun g i => φ (h g i)) ∈ trivialOn (W.tensor E) (pPlaces p))

def Divides (r : ℕ) (Θ : C) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (N : Submodule C (ι → C)) (l m : Fin r → ι → C),
    Realises A W S N (.span C (.range l) ⊔ .span C (.range m)) ∧ FittLe N (r - 1) ⊥ ∧
      FittLe (N ⊔ .span C (.range l)) 0 (.span {Θ})

end ArtinSoluble.L.Rep

import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
namespace ArtinAllFields.Kron
variable {V X M : Type} [TopologicalSpace X] [AddCommGroup M] {O : Set X}

protected theorem IsDist.kuhn {n : ℕ} {c : List V → Set X → M} {v : Finset (Fin n) → V}
    (h : ∀ s, (∀ x ∈ s, ∃ T, v T = x) → IsDist O (c s)) : IsDist O fun U => kuhn (c · U) v := by
  simp only [← kuhn_apply]; exact kuhn_mem (S := dists M O) fun s _ => h s

end ArtinAllFields.Kron

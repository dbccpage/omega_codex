import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.SurfaceWordStatements

open Matrix

namespace PadicSections
namespace B

def PadicPencilConstants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (e : Fin 3 → (ι → ℤ_[p]))
    (A : Fin 2 → Matrix ι ι ℤ_[p]),
    LinearIndependent (ZMod p) (fun k i => PadicInt.toZMod (e k i)) →
    (∀ u ∈ Submodule.span ℤ_[p] (Set.range e), A 0 *ᵥ u = 0 → u = 0) →
    (∃ u ∈ Submodule.span ℤ_[p] (Set.range e), LinearIndependent ℤ_[p] ![A 0 *ᵥ u, A 1 *ᵥ u]) →
    ∃ e' : Fin 3 → (ι → ℤ_[p]),
      (∀ k i, PadicInt.toZMod (e' k i) = PadicInt.toZMod (e k i)) ∧
      (∀ k, e' k ∈ Submodule.span ℤ_[p] (Set.range e)) ∧
      (∃ i : ℕ, ∀ c : Fin 3 → ℤ_[p], (∃ k, IsUnit (c k)) →
        ∃ b, ¬ (p : ℤ_[p]) ^ (i + 1) ∣ (A 0 *ᵥ ∑ k, c k • e' k) b) ∧
      (∃ s : ℕ, ∀ k, ∃ b b', ¬ (p : ℤ_[p]) ^ (s + 1) ∣
        ((A 0 *ᵥ e' k) b * (A 1 *ᵥ e' k) b' - (A 0 *ᵥ e' k) b' * (A 1 *ᵥ e' k) b))

end B
end PadicSections

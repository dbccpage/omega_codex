import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.HolomorphicVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.ContourIntegral
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} (Λ : Legs F)

theorem exists_hasVectors (hp : p ≠ 2) : ∃ Fr : Blk.Frame K, IsFrame Λ Fr ∧
    ∀ (J V : Type) [Fintype J] [DecidableEq J] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist V] [CompleteSpace V]
      (ε : J → Chars Kˣ ℂ_[p]) m v, (∀ j, IsLocallyConstant (ε j)) → IsBounded (V := V) Λ ε v → ∃ n > 0, HasVectors Λ Fr ε m n v := by
  refine ⟨_, PuncturedDisc₂.isFrame Λ hp, fun J V _ d _ _ _ _ ε m v hε b => ?_⟩
  have o : LinearOrder J := .lift' _ (Fintype.equivFin J).injective
  obtain rfl : d = o.toDecidableEq := Subsingleton.elim _ _
  obtain ⟨I, h⟩ := exists_isIntegral hε b
  exact h.hasVectors hp hε m
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals

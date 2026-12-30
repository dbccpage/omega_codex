import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.Main
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {J V : Type} [LinearOrder J] [Fintype J] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist V] [CompleteSpace V]

theorem exists_isIntegral {ε : J → Kˣ →ₜ* ℂ_[p]ˣ} (hε : ∀ j, IsLocallyConstant (ε j)) {v} (h : IsBounded (V := V) Λ ε v) :
    ∃ I, IsIntegral (Λ := Λ) ε v I := ContourIntegrals.exists_integral hε h
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals

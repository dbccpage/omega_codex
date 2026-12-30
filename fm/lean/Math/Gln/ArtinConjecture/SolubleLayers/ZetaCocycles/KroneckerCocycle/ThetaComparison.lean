import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.Main
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} (o : Fin d ≃ J) {Γ : Type} [Group Γ] {ρ : Γ →* GL J ℂ}
  {I : Type} [MulAction Γ I] (A : Atlas ρ I)

theorem Atlas.compare (hd : d ≠ 0) {N : Submodule ℂ (Frac J)} {c} (hc : A.IsCocycle o N c) {H : I → Matrix J J ℂ}
    (hH : IsMetric ρ H) : ∃ β : List I → Frac J →ₗ[ℂ] ℂ, IsCochain ρ β ∧ ∀ α ∈ N, ∀ v : Fin d → I,
      (-1) ^ d * c (.ofFn v) α 0 = gauss (fun j => H (v (o.symm j))) α + cob (fun s => β s α) (.ofFn v) :=
  (DolbeaultComparison.isHolCocycle A o N hc).compare hd hH

end ArtinSoluble.Z.K

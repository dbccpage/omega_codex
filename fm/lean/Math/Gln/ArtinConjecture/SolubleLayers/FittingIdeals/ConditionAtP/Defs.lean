import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.DiscreteModules
namespace ArtinSoluble.R.Local
open DiscreteCohomology
variable {G : Type} [Group G] [TopologicalSpace G] {K : Subgroup G} {R : Type} [Ring R]
  {V M Q : Type} [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]

def aug (ρ : Representation R K M) (D : Subgroup G) : Submodule R M :=
  Submodule.span R {x | ∃ g : K, (g : G) ∈ D ∧ ∃ m, x = ρ g m - m}

structure Short (ρV : Representation R K V) (ρM : Representation R K M) (ρQ : Representation R K Q)
    (i : V →ₗ[R] M) (π : M →ₗ[R] Q) : Prop where
  inj : Function.Injective i
  exact : Function.Exact i π
  surj : Function.Surjective π
  i_comm : ∀ g x, i (ρV g x) = ρM g (i x)
  π_comm : ∀ g x, π (ρM g x) = ρQ g (π x)

abbrev triv (K : Subgroup G) (q : ℕ) := Representation.trivial (ZMod q) K (ZMod q)

structure IsDual (K D : Subgroup G) (q : ℕ) : Prop where
  char : ∃ ν ∈ Z1 (triv K q) D, ∃ t : K, (t : G) ∈ D ∧ ν t = 1
  order : ∃ ξ ∈ Z2 (triv K q) D, ∀ c, (fun a b => ξ a b * c) ∈ B2 (triv K q) D → c = 0
  detect : ∀ (R W : Type) [CommRing R] [AddCommGroup W] [Module R W] (ρ : Representation R K W), Smooth ρ →
    (∀ w : W, q • w = 0) → ∀ z ∈ Z2 ρ D, (∀ a b, z a b ∈ aug ρ D) → z ∈ B2 ρ D

end ArtinSoluble.R.Local

import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.LiftedColumns
namespace ArtinAllFields.EF.Sh.Meta
variable {n q : ℕ} {K E : Type} [Field K] [CharZero K] [Group E] {π : E →* GL (Fin (n + 1)) K} {ℓ : Kˣ →* E} {C : Subgroup Kˣ} {𝔪 : NonUnitalSubring K}

theorem IsCover.exists_split (h : IsCover q π ℓ C 𝔪) : ∃ s τ, IsSplit π ℓ C 𝔪 s τ := MetaplecticSplitting.main h

end ArtinAllFields.EF.Sh.Meta

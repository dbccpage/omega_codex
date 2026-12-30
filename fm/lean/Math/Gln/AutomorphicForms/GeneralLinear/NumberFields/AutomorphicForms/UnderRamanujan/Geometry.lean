import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.Composition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.FilteredMeans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.EigenformChoices

namespace GeneralLinearForms.UnderRamanujan
open FormsAsCovers.Summit FormsAsCovers.Summit.Main Grand FormsAsCovers.Graph FormsAsCovers.Close Filter NumberField
open FormsOfAllRanks.Statement (Eigenform)

theorem geometry' (ram : ∀ n, RamanujanBound.Statement.Ramanujan n) {k : Type} [Field k] [NumberField k] {m : ℕ} [IsCyclotomicExtension {4} ℚ k] (f : Eigenform m k)
    (rank : 3 ≤ m) (allowed : Allowed f) : Geometry f := by
  refine gaussian_cases (p := fun _ _ _ m f => 3 ≤ m → Allowed f → Geometry f) f (by omega) ?_ rank allowed
  rintro n _ _ _ _ complex i hi two f rank ⟨ι, coords, N, pos, μ, φ, ne, form, allowed⟩ L _ _ Θ equipped null
  obtain ⟨B, suits⟩ := Total.exists_suits hi two (coords ⟨Classical.arbitrary _, complex.1 _⟩)
  obtain ⟨U, same⟩ := exists_universe ⟨n, rank, ι, coords, B, suits, φ, ne, f.S, f.α, form,
    fun v good => ram _ _ v f.φ _ f.cusp (f.satake v good), ⟨N, Nat.pos_of_ne_zero pos⟩, μ, allowed⟩ Θ equipped
  exact Universe.IsUncorrelated.not_persists (U := U) fun C real => (null _ _ same).imp (· (U.belongs real)) (· (U.belongs real))

theorem geometry (ram : ∀ n, RamanujanBound.Statement.Ramanujan n) : Link.A.Geo := fun _ _ _ _ _ f h a => geometry' ram f h a

end GeneralLinearForms.UnderRamanujan

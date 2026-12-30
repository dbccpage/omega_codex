import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.CompactGroupSurjection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section
set_option linter.style.haveILetI false

theorem absoluteGalois_surjective_onto_group : Gal_Cut := by
  intro k _ _ _ M _ _ _ _ _ G _ _ _ _ _ _ G1 _ _ _ _ _ _ KK _ _ af j q hL hFx hq hqs hk
  letI : Algebra M KK := (j : M →+* KK).toAlgebra
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have hO : ∀ z : KK, IsOpen {f : G | af f z = z} := hL.2
  have hF : ∀ z : KK, (∀ f : G, af f z = z) → z ∈ Set.range (algebraMap M KK) := fun z h => (hFx z).1 h
  have hM : ∀ (f : G) (m : M), af f (algebraMap M KK m) = algebraMap M KK m :=
    fun f m => (hFx (j m)).2 ⟨m, rfl⟩ f
  obtain ⟨ι, ρ, h1, h2, h3, h4, h5, h6⟩ := absoluteGalois_surjective_onto_compact_group hO hF hM q hq hqs hk
  exact ⟨(ι : KK →+* AlgebraicClosure M), ρ, h1, h2, fun m => ι.commutes m, h3, h4, h5, h6⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois

import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Admissible
import Gln.ArtinConjecture.AllFields.PatchedComplexes.DeepPrimes.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.Descent
import Gln.ArtinConjecture.AllFields.PatchedComplexes.TangentVariation.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Sheet
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CurveWithParameters.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Thickenings.Main
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

namespace IsReal
variable (H : IsReal Pa Th)
include H

theorem good (s : σ.Seed) : s.GoodMoves := TangentVariation.good H s

theorem thick {σ : Spot Th S (Fin.last n)} (s : σ.Seed) : s.ThickMoves := Thickenings.thick H s

theorem deep (s : σ.Seed) : s.DeepMoves := fun v i ρ sp dp 𝔶 y cr le => by
  obtain ⟨c, hc, av⟩ := exists_section sp
  obtain ⟨a⟩ := exists_at_crossing H hc sp dp cr
  obtain ⟨r, h⟩ := SmoothCrossing.exists_refl a sp dp av cr.off (Ideal.map_le_iff_le_comap.1 cr.le)
  obtain ⟨sm, co⟩ := a.smooth_crossing H av s sp dp cr le
  exact DeepPrimes₂.main H h sm cr (fun b k => (co b k).1) (a.crossing_more H av s sp dp cr le) (At.descend_here H sm) (At.descend_there H sm)

theorem curve (s : σ.Seed) : s.CurveMoves := Cv.curve H s (H.good s)

theorem tangent (s : σ.Seed) : s.TangentMoves := fun _ _ sp wild _ => TangentVariation.tangent H sp wild

theorem moves : Th.Moves := ⟨H.good, H.thick, H.deep, H.curve, H.tangent⟩

end IsReal
end ArtinAllFields.CyclicPatchedModules

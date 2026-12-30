import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Polar
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble Iwasawa
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCoef p O]

theorem L2.hypP (h : S.L2) : S.ZetaDivisorCondition := fun d => ⟨CyclicPatchedModules.PolarWords.primitive h d, fun _ lo c _ m => CyclicPatchedModules.PolarWords.polar h d lo c m⟩
theorem Large.polar (h : S.Large) : S.Polar := ⟨h.1.ample, h.2.hypP⟩
instance : CoeOut S.Large S.Polar := ⟨Large.polar⟩
theorem ZetaDivisorCondition.primitive (h : S.ZetaDivisorCondition) {ζ : Iwasawa O S.LevelClassGroup} (d : ζ ∣ mapCoeff S.LevelClassGroup (padicIntHom p O) S.zeta) : Iwasawa.IsPrimitive ζ := (h d).1

end ArtinAllFields.Fld.Lev

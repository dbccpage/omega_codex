import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.RowSpanPreservingMaps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.BandLifts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.GhostComponents
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.WittShearsModQ
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.Atoms

namespace TranscendenceDegreeOne.E
theorem rX : PartsDef33 := fun c κ v i _ _ _ _ _ G => Rc.regX i (rAlg c κ v i) (rHon rAlg c κ) G ⟨rHat c κ v i, fun C h => Rc.indP C h⟩
theorem regsStmt : PartsDef34 := have a : PartsDef25 := rAff rStar (rHon rAlg)
  parts_lemma125 rKit rAlg rHat (rHon rAlg) a (rGh rAlg a) (rqStmt JetModuleSystems.S.jets_to_all_modules rAlg rHat a (rGh rAlg a)) rX
theorem registerStatement_holds : RegisterStatement := fun k A dg 𝒮 𝒮₁ => (regsStmt k A dg 𝒮 𝒮₁).mono fun _ h 𝕂 ℛ 𝒞 _ _ _ _ c a b d e => (h 𝕂 ℛ 𝒞 c a b d e).reg

end TranscendenceDegreeOne.E

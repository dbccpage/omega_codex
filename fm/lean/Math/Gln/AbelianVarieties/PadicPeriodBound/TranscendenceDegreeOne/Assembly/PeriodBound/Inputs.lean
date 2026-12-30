import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Assembly.PeriodBound.AllStatements
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ImageEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Assembly.PeriodBound.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Assembly.LegendreFamily.Membership

namespace TranscendenceDegreeOne.E
open MumfordTateTateForms.LU.S Two
theorem hulAll {P : ∀ {k ℛ 𝒞} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A 𝕂} {c : Rc A 𝕂 k ℛ 𝒞} {V : Type} [Fintype V], HullContext c V → Prop}
    (f : AllH fun h => TE.HullAuxiliaryLaws h → h.Prd → h.Sho → h.OLaw → h.Star → P h) : AllH P := fun k A dg 𝒮 𝒮₁ =>
  ((hull k A dg 𝒮 𝒮₁).and (f k A dg 𝒮 𝒮₁)).mono fun _ ⟨H, f⟩ 𝕂 ℛ 𝒞 _ _ _ _ c a b d e V _ h =>
    let ⟨M, _, H, X, P, S, O, T, _⟩ := H 𝕂 ℛ 𝒞 c a b d e V h
    f 𝕂 ℛ 𝒞 c a b d e V h ⟨M, H, X⟩ P S O T
theorem hull_input_one : AllH fun h => h.Prd := hulAll fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P _ _ _ => P
theorem hull_input_two : AllH fun h => TE.HullAuxiliaryLaws h ∧ h.Prd := hulAll fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t P _ _ _ => ⟨t, P⟩
theorem hull_input_three : AllH fun h => TE.HullAuxiliaryLaws h ∧ h.Prd ∧ h.Sho ∧ h.Star := hulAll fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t P S _ T => ⟨t, P, S, T⟩
theorem periodBound_input_holds : Eng where
  cx := some
  hul := hulAll fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t P _ O T => ⟨t.M, t.H, t.X, P, O, T⟩
  bar := ⟨bar, whole_jets_laws, smallJetsStatement_holds, ats.1, ats.2, cones.{0}.2.1⟩
  sec := ⟨truncatedSections_of_series_properties MumfordTateTateForms.LU.S.polynomialPresentation_holds truncatedSeriesSplitting_holds algebraicProperty_holds truncatedSeriesRecursion_holds truncatedSeriesSpan_holds (truncatedSeriesHeightBound_of_recursion truncatedSeriesRecursion_holds), Two.cut.2.1, truncatedSeriesMoving_holds, Two.cut.2.2⟩
end TranscendenceDegreeOne.E

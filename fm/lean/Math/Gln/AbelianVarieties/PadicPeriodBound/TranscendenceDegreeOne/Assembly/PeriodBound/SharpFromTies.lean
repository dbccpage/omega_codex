import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.BoundFromEqualityCase
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.BlockPreservingMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.MeanIsometricRelation
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.ChangeOfCentres
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.Nearness
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.ClassSheets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.Chain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.Part01
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.Part02
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.TurnedReadings
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.Centres

namespace TranscendenceDegreeOne.E
theorem rows : Rows := ⟨⟨twist_proposition, two_sources_holds, hull_points_on_cover_holds, nearness_holds, change_of_centres, class_sheet_pairs, turnedReadingsStatement_holds⟩, mean_isometric_relation, turned_reading_lower_bound, turned_reading_moves, chain_holds₂, sheetTurnsStatement_holds, tieToChainCutStatement_holds, valuesAtPointStatement_holds, tie_to_chain_auxiliary_statement_holds⟩
theorem fin_of (h : Eng) : FinStmt := fJoin h rows
theorem sharp_of (h : Eng) (a : ℕ) (t : Ties (fun Φ l K z _ e => ∀ [Fact l.Prime], Φ.PeriodBoundDef1 l K z e) a) : MumfordTateTateForms.LG.Sharp a := tie_to_chain_sharp_statement_holds a (fin_of h _ a t)

end TranscendenceDegreeOne.E

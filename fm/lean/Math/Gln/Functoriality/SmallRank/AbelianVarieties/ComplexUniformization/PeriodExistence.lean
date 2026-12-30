import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodFibres
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ContinuousFamiliesWeilPairing
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.ProjectiveModules
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodDiscreteness
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.Normalisation
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.ExponentialMap
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ExponentialNaturality
namespace UnitaryShimuraModels
open PeriodMap₃ in
theorem periodExists_of_hypotheses (per : UniformisationInFamilies) (uniformisationExists₄ : UniformisationExists₂) (unsurj : UniformisationSurjective₃) (uniff : UnIff) (ent : Entry) (lv : LevelStructureCalculus)
    (rc : RelCalc) (ob : ModuliObjectBaseChange) : PerEx :=
  perEx ⟨exponentialCalculus_holds, presentationIsomorphism_holds₂, presentationOfUniformisation_holds, comparison_holds₂, auxiliary_statement_holds₃, one_holds₂, periodDiscreteness_holds, spanPsi_holds, presentationTransport_holds₂, continuousFamilyCalculus_holds, torsion_continuity,
    weilPairing_continuity, chart_localisation_holds, shrink_holds, vector_normalisation, matrix_det_normalisation, projective_free_after_localisation, per, uniformisationExists₄, unsurj, uniff, ent, lv, rc, ob⟩
end UnitaryShimuraModels

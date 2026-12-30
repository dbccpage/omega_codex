import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralStatements
import Gln.Functoriality.SmallRank.LocalFields.Completions.LocalDegreeAndNorms
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.R
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct SimpleTraceFormula SimpleTraceFormula.CompletionExtension₄ SimpleTraceFormula.LocalDegreesAndTwists
theorem eta : QuadraticCharacterProperties := fun k k' _ _ d s σ η C hd => by
  let _ := (incl C.le).toAlgebra
  have hA : algebraMap k k' = incl C.le := rfl
  have Cn := C.cyclicExtensionNormCharacter_of_cycExt ClassFieldsTheory.reciprocity_main_statements.gr hd
  obtain ⟨g1, -, g3, -, -, g6⟩ := LocalCoefficients.BaseChangeRankOne.cyc_gal Cn
  have fr : Module.finrank k k' = d := (F.index_Gal C.le).symm.trans g6
  refine ⟨g1, fr, ⟨LocalCoefficients.BaseChangeRankOne.aut Cn, rfl, g3⟩, fun u w => ext_iff C.le hA u w, splitIn_iff C.le hA,
    fun w => BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree C.le w, fun u x hs => ?_⟩
  obtain ⟨w, ι, hι, hs⟩ := hs
  obtain ⟨b, rfl⟩ := exists_localNorm_eq_of_surjective C.le hA hι hs x
  exact character_localNorm_eq_one C hA ((ext_iff C.le hA u w).1 ⟨ι, hι⟩) b
end UnitaryWhittaker.R

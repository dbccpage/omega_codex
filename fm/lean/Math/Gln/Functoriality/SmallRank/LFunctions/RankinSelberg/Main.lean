import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.BesselFactorisation
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.Main
section
namespace RankinSelbergTheory.Main
theorem pole' : Pole' := pole_of BesselFactorisation.besFac
theorem pole : Pole := pole'.pole
theorem archMultiplicativityGLnGL2₂ : ArchMultiplicativityGLnGL2 := archMultiplicativityGLnGL2_of_maassFactorisation BesselFactorisation.besFac
theorem multiplicativityGL2GL2 : BaseChangeAndInduction.Mul22 := multiplicativityGL2GL2_of_maassFactorisation BesselFactorisation.besFacG
end RankinSelbergTheory.Main
end
section
namespace RankinSelbergTheory.Main
theorem gj0 : GodementJacquetGammaFactor := GodementJacquetArchimedean.godementJacquetGammaFactor_holds
theorem h3 : H3 := h3_of gj0
theorem all : JacquetShalikaBound₂ ∧ Part ∧ Ent ∧ GlobalFunctionalEquation₂ ∧ GodementJacquetGammaFactor ∧ ArchMultiplicativityGLnGL2 ∧ Pole ∧ Pole' ∧ Avg ∧ Dens ∧ ArchimedeanComponentProperty ∧ CrudeArchimedeanBound ∧ H0 ∧ H1 ∧ H2 ∧ H3 ∧ LocalFactorsHaveNoPoles₂ ∧ Sha ∧
    AutomorphicRepresentationsGL.CuspidalSupportUniqueness ∧ AutomorphicRepresentationsGL.RankinSelbergBoundedInStrips ∧ AutomorphicRepresentationsGL.JacquetShalikaIsobaricClassification ∧ BaseChangeAndInduction.Mul22 :=
  ⟨js, part, ent, fe, gj0, archMultiplicativityGLnGL2₂, pole, pole', avg, dens, ms, ms0, h0, h1, h2, h3, localFactorsHaveNoPoles_holds, sha, cuspidal_support_uniqueness, gs, isobaric_strong_multiplicity_one, multiplicativityGL2GL2⟩
end RankinSelbergTheory.Main
end

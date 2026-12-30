import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.JacobsonFormula.Main
import Gln.AnabelianGeometry.Foundations.Algebra.ReducedMonomials.Nilpotent
import Gln.AnabelianGeometry.Foundations.Algebra.WiebeTheorem.Main
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.NonspecialDivisorExistence
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Main
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.PointAssembly
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.SeparatingJets
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisCoordinates
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.Main
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Part01
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.LocalData
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.ArtinRingStatements
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.Differentials
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.Main
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.Main
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.ModuloConstants
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.Finiteness
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesMatrices.Main
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.CoordinatesAndExpansions
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.Main
import Gln.AnabelianGeometry.Foundations.Curves.SeriesEvaluation.Main
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.SeparatingAssembly

namespace PadicSections
namespace G

theorem hOut_holds : ThetaSetProper :=
  hOut_of_leaves ⟨hJac_holds, hNil_holds, wiebeDetNeZero_holds, existsReducedNonspecial_holds, hExact_holds,
    hCore_of_leaves2 existsUniquePBasisCoords_holds separatingJetCriterion_holds hT_holds
      (hPts_of_leaves hDat_holds (hTh_of_leaves hMod_holds
        (artinRingVanishing_of_artinRingConclusion hOm_holds hReg_holds hFrob_holds nilpotentMemCoeffIdeal_holds hFin_holds) hLin_holds)
        (pointsOfThetaNeZero_of_det_ne_zero existsUniquePBasisCoords_holds existsCoordsAndExpansions_holds hTw_holds hEv_holds pointsOfEvaluatedDet_holds)),
    hAsm_holds⟩

end G
end PadicSections

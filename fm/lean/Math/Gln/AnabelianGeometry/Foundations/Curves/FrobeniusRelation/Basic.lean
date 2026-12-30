import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.ArtinRingStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.ReductionToHypotheses
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.UniformizerNotPower

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z

theorem cartier_exists_isUnif_dd_frobenius_relation (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
    [Algebra k F] (hp : p.Prime) (hF : IsFunField k F) :
    ∃ (V : HPlace k F) (t : F), IsUnif V t ∧ dd (k := k) t ≠ 0 ∧
      (∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t) ∧
      ∃ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier p C ∧
        CartierTopCoeffFormulaOn p k F ∧ CartierDividesOrderOn p k F := by
  have hF' := PadicSections.K.frobenius_uniformizerPowersSpan_holds p
  have hD := PadicSections.K.valueZPowUniformizer_holds p
  have hM := PadicSections.K.frobeniusTermOrderGe_holds p
  have hZ := PadicSections.K.infiniteOrderEqZero_holds p
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} p hM hZ
  have hS1 := formsSpannedByDUniformizerImplication_holds.{0} p hF'
  have hDt := dUniformizerNeZeroImplication_holds.{0} p hF' hDU
  have hCh := cartierTopCoeffFormulaUnconditional_holds.{0} p
  have hCD := cartierExistsOfUniformizerImplication_holds.{0} p hF' hDU hS1 hDt hCh
  have hCO := cartierDividesOrderImplication_holds.{0} p hF' hD hM hCh
  have hP := OCaInPlaceLOf_pf.{0} p (placesDiscreteImplication_holds.{0} p (placeHasTranscendentalUnconditional_holds.{0} p)
    (finiteOverTranscendentalUnconditional_holds.{0} p) (valueCosetsBoundUnconditional_holds.{0} p) (discreteOfCosetBoundUnconditional_holds.{0} p))
  obtain ⟨V, t, ht⟩ := hP k F hp hF
  obtain ⟨C, hC⟩ := hCD k F hp hF V t ht
  exact ⟨V, t, ht, hDt k F hp hF V t ht, hS1 k F hp hF V t ht, C, hC, hCh k F hp hF, hCO k F hp hF⟩

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremByTrace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues

namespace PadicSections
namespace V

open B

def NonzeroFormHasDivisor : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ ω : KaehlerDifferential k F, ω ≠ 0 →
    ∃ K : HDiv k F, ∀ E : HDiv k F, O.FormIn E ω ↔ -K ≤ E

def FormDivisorOfResidueMaps : Prop := CurveBasicProperties.{0} → ResidueMapExists₂ → NonzeroFormHasDivisor

def CanonicalRiemannRochOfResidues : Prop :=
  CurveBasicProperties.{0} → RiemannRochAlgClosed.{0} → ResidueMapExists₂ → NonzeroFormHasDivisor → ResidueTheoremSum → RiemannRochCanonical₂.{0}

def ResidueSumOfTraceLemmas : Prop :=
  CurveBasicProperties.{0} → LaurentExpansionExists → ExpansionOfDerivative → SeparatingFunctionVanishingExists → TraceRegularAtZero → ResidueSumEqTraceValue → ResidueTheoremSum

theorem residueTheorem_of_residueSumZero (hE : ResidueMapExists₂) (hS : ResidueTheoremSum) : ResidueTheoremAlgClosed₂.{0} := by
  intro k F _ _ _ _ hF
  exact ⟨hE k F hF, fun r hr ω => hS k F hF r hr ω⟩

def FormsResiduesFactsAlgClosed : Prop :=
  RiemannRochCanonical₂.{0} ∧ HolomorphicFormsDimEqGenus.{0} ∧ ResidueTheoremAlgClosed₂.{0} ∧ ResidueMapExists₂ ∧ ResidueTheoremSum ∧ NonzeroFormHasDivisor ∧ HurwitzCyclicCover

theorem formsResiduesFacts_finiteClosure_of_algClosed (hK : RiemannRochCanonical₂.{0}) (hH : HolomorphicFormsDimEqGenus.{0}) (hE : ResidueMapExists₂) (hS : ResidueTheoremSum)
    (hF : NonzeroFormHasDivisor) (hU : HurwitzCyclicCover) : CurveTheoremsFiniteClosure := by
  refine ⟨fun k F _ _ _ _ _ h => hK k F h, fun k F _ _ _ _ _ h => hH k F h, hE,
    fun k F _ _ _ _ _ h => hF k F h, fun k F _ _ _ _ _ h => hS k F h,
    residueTheorem_of_residueSum hE (fun k F _ _ _ _ _ h => hS k F h), hU⟩

theorem formsResiduesFacts_algClosed_and_finiteClosure (hB : CurveBasicProperties.{0}) (hRR : RiemannRochAlgClosed.{0}) (sE : LaurentExpansionOfBaseFacts) (sR : ResidueMapOfLaurentExpansion)
    (sX : LineCoordinateOfRiemannRoch) (sL : LocalTraceOfLaurentExpansion) (sT : TraceResidueOfLaurentExpansion) (sS : ResidueSumOfTraceLemmas)
    (sF : FormDivisorOfResidueMaps) (sK : CanonicalRiemannRochOfResidues) (sH : HolomorphicFormsDimOfBasic.{0}) (sU : HurwitzCyclicCoverOfRiemannRoch) :
    FormsResiduesFactsAlgClosed ∧ CurveTheoremsFiniteClosure := by
  obtain ⟨hE0, hD⟩ := sE hB
  have hE := sR hE0 hD
  have hS := sS hB hE0 hD (sX hB hRR) (sL hB hE0 hD) (sT hB hE0 hD)
  have hF := sF hB hE
  have hK := sK hB hRR hE hF hS
  have hH := sH hB hK
  have hU := sU hB hRR
  exact ⟨⟨hK, hH, residueTheorem_of_residueSumZero hE hS, hE, hS, hF, hU⟩, formsResiduesFacts_finiteClosure_of_algClosed hK hH hE hS hF hU⟩

end V
end PadicSections

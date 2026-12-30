import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.FiniteExtension
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace EigenvalueRatioUnit

def BadPlacesFiniteOfGoodInfinite : Prop :=
  HR.UnitRootPart → AuxiliaryStatementThirteen → TensorDualLatticeExists → ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
  ∀ (ka Dd : Type) [Field ka] [Finite ka] [CharP ka p] [Field Dd] [Algebra ka Dd],
    B.IsFunField ka Dd → ∀ W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E, HE.Unram W →
    {s : ValuationSubring Dd | s ≠ ⊤ ∧ ∀ w : ValuationSubring (HE.Cl Dd), HE.below w = s →
        Good ι PP W w}.Infinite →
    (Bad ι PP W).Finite

def EigenvalueRatioAlgebraic : Prop :=
  HR.UnitRootPart → AuxiliaryStatementThirteen → TensorDualLatticeExists → ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
  ∀ (ka Dd : Type) [Field ka] [Finite ka] [CharP ka p] [Field Dd] [Algebra ka Dd],
    B.IsFunField ka Dd → ∀ W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E, HE.Unram W →
    {s : ValuationSubring Dd | s ≠ ⊤ ∧ ∀ w : ValuationSubring (HE.Cl Dd), HE.below w = s →
        Good ι PP W w}.Infinite →
    HasAlgebraicEigenvalueRatios ι W

def LFunctionRationalOfTraceFormula : Prop := CurveTraceFormula.Stmt → EulerProductSignedSet.FirstPartProposition → EulerProductSignedSet.SecondPartProposition → LFunctionRationalOffFinite

theorem badPlacesFiniteOf_of (h1 : AuxiliaryStatementThirteen) (h2 : TensorDualLatticeExists) (hb : BadPlacesFiniteOfGoodInfinite) : BadPlacesFiniteOf HR.UnitRootPart := by
  intro hur l p _ hp hlp E _ _ _ _ _ ι PP hPP ka Dd _ _ _ _ _ hF W hW hinf
  exact hb hur h1 h2 l p hp hlp E ι PP hPP ka Dd hF W hW hinf

theorem badPlacesEmptyOf_of (h1 : AuxiliaryStatementThirteen) (h2 : TensorDualLatticeExists) (hc : EigenvalueRatioAlgebraic) (h3b : LFunctionRationalOfTraceFormula) (h3d : BadPlacesEmptyOfTrivialModSq)
    (h3e : TrivialModSqOverExtension) (hA : EulerProductSignedSet.FirstPartProposition) (hB : EulerProductSignedSet.SecondPartProposition) (hB' : EulerProductIntegrality.EulerProductIntegralRankOne) :
    BadPlacesEmptyOf HR.UnitRootPart CurveTraceFormula.Stmt := by
  intro hur htf l p _ hp hlp E _ _ _ _ _ ι PP hPP ka Dd _ _ _ _ _ hF W hW hinf hfin
  have halg := hc hur h1 h2 l p hp hlp E ι PP hPP ka Dd hF W hW hinf
  obtain ⟨ka', Dd', _, _, _, _, _, hF', W', hW', halg', hfin', hback, R, hR, hR1⟩ :=
    h3e h1 h2 l p hp hlp E ι PP hPP ka Dd hF W hW halg hfin
  exact hback (h3d (h3b htf hA hB) hA hB hB' h1 h2 l p hp hlp E ι PP hPP ka' Dd' hF' W' hW'
    halg' ⟨R, hR, hR1⟩ hfin')

theorem coefficientReconstruction_of_unitRoot_traceFormula (h1 : AuxiliaryStatementThirteen) (h2 : TensorDualLatticeExists) (hb : BadPlacesFiniteOfGoodInfinite) (hc : EigenvalueRatioAlgebraic) (h3b : LFunctionRationalOfTraceFormula)
    (h3d : BadPlacesEmptyOfTrivialModSq) (h3e : TrivialModSqOverExtension) (hA : EulerProductSignedSet.FirstPartProposition) (hB : EulerProductSignedSet.SecondPartProposition) (hB' : EulerProductIntegrality.EulerProductIntegralRankOne) :
    HR.UnitRootPart → CurveTraceFormula.Stmt → LocalFieldExtensionStatement :=
  of_leaves _ _ (badPlacesFiniteOf_of h1 h2 hb) (badPlacesEmptyOf_of h1 h2 hc h3b h3d h3e hA hB hB')

end EigenvalueRatioUnit
end G
end PadicSections

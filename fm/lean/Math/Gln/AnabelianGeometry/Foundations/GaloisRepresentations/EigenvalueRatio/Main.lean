import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace EigenvalueRatioUnit

def Good {Dd E : Type} [Field Dd] [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)) (W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E)
    (w : ValuationSubring (HE.Cl Dd)) : Prop :=
  ∀ g, HE.FrobAt g w → HE.IsAlgebraicIntegralAt ι PP (HE.tau W g)

def Bad {Dd E : Type} [Field Dd] [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)) (W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E) :
    Set (ValuationSubring Dd) :=
  {s | ∃ w : ValuationSubring (HE.Cl Dd), w ≠ ⊤ ∧ HE.below w = s ∧ ¬ Good ι PP W w}

def BadPlacesFiniteOf (UR : Prop) : Prop :=
  UR → ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
  ∀ (ka Dd : Type) [Field ka] [Finite ka] [CharP ka p] [Field Dd] [Algebra ka Dd],
    B.IsFunField ka Dd → ∀ W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E, HE.Unram W →
    {s : ValuationSubring Dd | s ≠ ⊤ ∧ ∀ w : ValuationSubring (HE.Cl Dd), HE.below w = s →
        Good ι PP W w}.Infinite →
    (Bad ι PP W).Finite

def BadPlacesEmptyOf (UR TF : Prop) : Prop :=
  UR → TF → ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
  ∀ (ka Dd : Type) [Field ka] [Finite ka] [CharP ka p] [Field Dd] [Algebra ka Dd],
    B.IsFunField ka Dd → ∀ W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E, HE.Unram W →
    {s : ValuationSubring Dd | s ≠ ⊤ ∧ ∀ w : ValuationSubring (HE.Cl Dd), HE.below w = s →
        Good ι PP W w}.Infinite →
    (Bad ι PP W).Finite → Bad ι PP W = ∅

theorem of_leaves (UR TF : Prop) (hU : BadPlacesFiniteOf UR) (hT : BadPlacesEmptyOf UR TF) :
    UR → TF → LocalFieldExtensionStatement := by
  intro hur htf l p _ hp hlp E _ _ _ _ _ ι PP hPP ka Dd _ _ _ _ _ hF W hW hinf w hw g hg
  have hfin := hU hur l p hp hlp E ι PP hPP ka Dd hF W hW hinf
  have hemp := hT hur htf l p hp hlp E ι PP hPP ka Dd hF W hW hinf hfin
  by_contra h
  have hmem : HE.below w ∈ Bad ι PP W := ⟨w, hw, rfl, fun hG => h (hG g hg)⟩
  rw [hemp] at hmem
  exact hmem

end EigenvalueRatioUnit
end G
end PadicSections

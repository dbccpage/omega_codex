import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.IntegralityCriterion
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.AdjointLattice
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.LFunctionRationality
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.Residue

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace EigenvalueRatioUnit

def IsTensorDualOnLattice (l : ℕ) [Fact l.Prime] {E Dd : Type} [Field E] [Algebra ℚ_[l] E] [TopologicalSpace E] [Field Dd]
    (W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E)
    (R : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 4) E) : Prop :=
  (∀ i j, Continuous fun g => (R g : Matrix (Fin 4) (Fin 4) E) i j) ∧
  (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin 4) (Fin 4) E) i j)) ∧
  (∀ g, W g = 1 → R g = 1) ∧
  ∀ g (a b : AlgebraicClosure E),
    (Matrix.charpoly (W g : Matrix (Fin 2) (Fin 2) E)).map (algebraMap E (AlgebraicClosure E)) =
      (X - C a) * (X - C b) →
    (Matrix.charpoly (R g : Matrix (Fin 4) (Fin 4) E)).map (algebraMap E (AlgebraicClosure E)) =
      (X - C 1) ^ 2 * (X - C (a / b)) * (X - C (b / a))

def HasAlgebraicEigenvalueRatios {E Dd : Type} [Field E] [Field Dd] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  ∀ w : ValuationSubring (HE.Cl Dd), w ≠ ⊤ → ∀ g, HE.FrobAt g w → ∀ a b : AlgebraicClosure E,
    (Matrix.charpoly (W g : Matrix (Fin 2) (Fin 2) E)).map (algebraMap E (AlgebraicClosure E)) =
      (X - C a) * (X - C b) → a / b ∈ Set.range ι

def OneL2 (l : ℕ) [Fact l.Prime] {E Dd : Type} [Field E] [Algebra ℚ_[l] E] [Field Dd]
    (R : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 4) E) : Prop :=
  ∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin 4) (Fin 4) E) i j - (1 : Matrix (Fin 4) (Fin 4) E) i j)

def TrivialModSqOverExtension : Prop :=
  AuxiliaryStatementThirteen → TensorDualLatticeExists → ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
  ∀ (ka Dd : Type) [Field ka] [Finite ka] [CharP ka p] [Field Dd] [Algebra ka Dd],
    B.IsFunField ka Dd → ∀ W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E, HE.Unram W →
    HasAlgebraicEigenvalueRatios ι W → (Bad ι PP W).Finite →
    ∃ (ka' Dd' : Type) (_ : Field ka') (_ : Finite ka') (_ : CharP ka' p) (_ : Field Dd')
      (_ : Algebra ka' Dd'), B.IsFunField ka' Dd' ∧
    ∃ W' : HE.GK Dd' →* Matrix.GeneralLinearGroup (Fin 2) E, HE.Unram W' ∧ HasAlgebraicEigenvalueRatios ι W' ∧
      (Bad ι PP W').Finite ∧ (Bad ι PP W' = ∅ → Bad ι PP W = ∅) ∧
      ∃ R : HE.GK Dd' →* Matrix.GeneralLinearGroup (Fin 4) E, IsTensorDualOnLattice l W' R ∧ OneL2 l R

def BadPlacesEmptyOfTrivialModSq : Prop :=
  LFunctionRationalOffFinite → EulerProductSignedSet.FirstPartProposition → EulerProductSignedSet.SecondPartProposition → EulerProductIntegrality.EulerProductIntegralRankOne → AuxiliaryStatementThirteen → TensorDualLatticeExists → ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
  ∀ (ka Dd : Type) [Field ka] [Finite ka] [CharP ka p] [Field Dd] [Algebra ka Dd],
    B.IsFunField ka Dd → ∀ W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E, HE.Unram W →
    HasAlgebraicEigenvalueRatios ι W → (∃ R : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 4) E, IsTensorDualOnLattice l W R ∧ OneL2 l R) →
    (Bad ι PP W).Finite → Bad ι PP W = ∅

end EigenvalueRatioUnit
end G
end PadicSections

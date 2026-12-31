import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

def galoisDataGivesSenOperatorAtEveryPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 2 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U →
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ)
      (c' : ℝ), isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c'

def existsBaseOverOpenImageAtEveryPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 2 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up →
    ∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : openImageBaseOver d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables

def openGroupSplittingAtEveryPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 2 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up →
    (∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : openImageBaseOver d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom) ∧
    ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : openImageBaseOver d e act c up S),
      W4Norm S → S.sDom →
      openSubgroupLatticeActionStatement S ∧ ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
        openImageLeafDecomposition p d e act c up F S O L Y

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup

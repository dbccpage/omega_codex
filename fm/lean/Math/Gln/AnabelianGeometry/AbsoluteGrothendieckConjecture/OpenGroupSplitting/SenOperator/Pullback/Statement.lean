import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.OpenImageStatement

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt MvPowerSeries Filter Topology

noncomputable section

def tateBoundOpenGroup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G),
    openImageBaseOver d e act c up S → openSubgroupLatticeActionStatement S

def senOperatorOnLeafOverBase : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : openImageBaseOver d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    openActionHodgeTateData p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ) (c' : ℝ),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U → isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c' →
      IsOpen ((H1.comap O.res : Subgroup F.G) : Set F.G) ∧
      (∀ r ∈ admissibleNormRadii F.Cp p, ∀ i j, iwasawaPullbackCp O Y (T0 i j) ∈ tateAlgebraEqualRadius F.Cp S.g r) ∧
      (∀ σ ∈ H1.comap O.res, (U (O.res σ)).map (iwasawaPullback O Y) * (T0.map (iwasawaPullbackCp O Y)).map (Y.act σ) =
        ((U (O.res σ)).map (iwasawaPullback O Y)).map (fun f => Y.sF * Y.ds f) +
          T0.map (iwasawaPullbackCp O Y) * (U (O.res σ)).map (iwasawaPullback O Y)) ∧
      ∃ (n2 : ℕ) (c'' : ℝ), L.n0 ≤ n2 ∧
        ∀ n, n2 ≤ n → ∀ i j, S.snorm (Y.jt n (iwasawaPullbackCp O Y (T0 i j))) ≤ (p : ℝ) ^ ((n : ℝ) + c'')

def jetsOnLeafOverBase : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : openImageBaseOver d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    openActionHodgeTateData p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ) (c' : ℝ),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U → isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c' →
    ∃ n2 : ℕ, L.n0 ≤ n2 ∧ ∀ n, n2 ≤ n →
      ∀ χ : AddChar (padicRationalSpace p S.h) F.Cp, (∀ t ∈ S.T, χ t = 1) →
      ∃ g : Matrix (Fin R) (Fin R) S.PS, IsUnit g ∧ ∃ Q : Finset (Fin R),
        g.map S.E + (T0.map (iwasawaPullbackCp O Y)).map (fun f => taylorExpansionAtChar S χ (Y.jt n f)) * g =
          g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0)

def pulledCocycleIntegral₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : openImageBaseOver d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    openActionHodgeTateData p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U →
    ∀ σ ∈ H0.comap O.res, ∀ i j, (U (O.res σ)).map (iwasawaPullback O Y) i j ∈ S.integralPowerSeries

def pulledCocycleOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : openImageBaseOver d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    openActionHodgeTateData p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U →
    (U (O.res 1)).map (iwasawaPullback O Y) = 1

def pulledCocycleMul₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : openImageBaseOver d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    openActionHodgeTateData p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U →
    ∀ σ ∈ H0.comap O.res, ∀ τ ∈ H0.comap O.res,
      (U (O.res (σ * τ))).map (iwasawaPullback O Y) =
        (U (O.res σ)).map (iwasawaPullback O Y) * ((U (O.res τ)).map (iwasawaPullback O Y)).map (Y.act σ)

def pulledCocycleContinuous₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : openImageBaseOver d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    openActionHodgeTateData p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U →
    ∀ r ∈ admissibleNormRadii F.Cp p, ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in 𝓝 (1 : F.G), σ ∈ H0.comap O.res →
      ∀ i j, polyradiusGaussNorm (fun _ : Fin S.g => r)
        ((U (O.res σ)).map (iwasawaPullback O Y) i j - (1 : Matrix (Fin R) (Fin R) S.PS) i j) ≤ ε

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O

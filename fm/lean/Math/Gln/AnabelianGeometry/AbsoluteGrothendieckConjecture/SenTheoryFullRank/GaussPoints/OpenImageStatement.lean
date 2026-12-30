import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Statement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt MvPowerSeries Filter Topology

noncomputable section

def tateBoundOpenImage : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G),
    liesOverOpenImage d e act c up S → openSubgroupLatticeActionStatement S

def openImageSenOperatorPullback : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : liesOverOpenImage d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ) (c' : ℝ),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U → isSenOperatorPowerSeries p d e act c up H0 H1 U T0 n1 c' →
      IsOpen ((H1.comap O.res : Subgroup F.G) : Set F.G) ∧
      (∀ r ∈ admissibleNormRadii F.Cp p, ∀ i j, openImagePadicComplexPullback O Y (T0 i j) ∈ tateAlgebraEqualRadius F.Cp S.g r) ∧
      (∀ σ ∈ H1.comap O.res, (U (O.res σ)).map (openImagePadicIntPullback O Y) * (T0.map (openImagePadicComplexPullback O Y)).map (Y.act σ) =
        ((U (O.res σ)).map (openImagePadicIntPullback O Y)).map (fun f => Y.sF * Y.ds f) +
          T0.map (openImagePadicComplexPullback O Y) * (U (O.res σ)).map (openImagePadicIntPullback O Y)) ∧
      ∃ (n2 : ℕ) (c'' : ℝ), L.n0 ≤ n2 ∧
        ∀ n, n2 ≤ n → ∀ i j, S.snorm (Y.jt n (openImagePadicComplexPullback O Y (T0 i j))) ≤ (p : ℝ) ^ ((n : ℝ) + c'')

def openImageJetEigenvectors : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : liesOverOpenImage d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ) (c' : ℝ),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U → isSenOperatorPowerSeries p d e act c up H0 H1 U T0 n1 c' →
    ∃ n2 : ℕ, L.n0 ≤ n2 ∧ ∀ n, n2 ≤ n →
      ∀ χ : AddChar (padicRationalSpace p S.h) F.Cp, (∀ t ∈ S.T, χ t = 1) →
      ∃ g : Matrix (Fin R) (Fin R) S.PS, IsUnit g ∧ ∃ Q : Finset (Fin R),
        g.map S.E + (T0.map (openImagePadicComplexPullback O Y)).map (fun f => taylorExpansionAtChar S χ (Y.jt n f)) * g =
          g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0)

def openImagePulledCocycleIntegral : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : liesOverOpenImage d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    ∀ σ ∈ H0.comap O.res, ∀ i j, (U (O.res σ)).map (openImagePadicIntPullback O Y) i j ∈ S.integralPowerSeries

def openImagePulledCocycleAtOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : liesOverOpenImage d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    (U (O.res 1)).map (openImagePadicIntPullback O Y) = 1

def openImagePulledCocycleMul : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : liesOverOpenImage d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    ∀ σ ∈ H0.comap O.res, ∀ τ ∈ H0.comap O.res,
      (U (O.res (σ * τ))).map (openImagePadicIntPullback O Y) =
        (U (O.res σ)).map (openImagePadicIntPullback O Y) * ((U (O.res τ)).map (openImagePadicIntPullback O Y)).map (Y.act σ)

def openImagePulledCocycleContinuous : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : liesOverOpenImage d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    ∀ r ∈ admissibleNormRadii F.Cp p, ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in 𝓝 (1 : F.G), σ ∈ H0.comap O.res →
      ∀ i j, polyradiusGaussNorm (fun _ : Fin S.g => r)
        ((U (O.res σ)).map (openImagePadicIntPullback O Y) i j - (1 : Matrix (Fin R) (Fin R) S.PS) i j) ≤ ε

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements

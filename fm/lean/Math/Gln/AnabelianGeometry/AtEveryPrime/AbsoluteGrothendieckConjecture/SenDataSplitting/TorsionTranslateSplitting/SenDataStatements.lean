import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.SenDataStatements

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenFunctionGaussPoints.U MvPowerSeries

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def cosetSenDataViaQuotientAtEveryPrime : Prop := 2 ≤ p → ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (d' e' : ℕ)
    (act' : OpenInertiaAction p (d' + 1 + e')) (c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p]))
    (up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])) (O : openImageBaseOver d' e' act' c' up' S),
    W4Norm S → S.sDom → S.taAreMonomialVariables → ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
    ∀ (dA eA : ℕ) (actA : OpenInertiaAction p (dA + 1 + eA)) (cA : Fin (dA + 1) → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p]))
      (upA : Fin eA → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])), openActionHodgeTateData p dA eA actA cA upA →
    ∀ (q : padicRationalSpace p (dA + 1 + eA) →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')),
      (∀ a : padicRationalSpace p (dA + 1 + eA), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖q a i‖ ≤ 1) →
      (∀ σ a, q (actA σ a) = act' σ (q a)) →
    ∀ (lam : Fin (dA + 1) → F.Cp) (mu : Fin eA → Fin S.e → F.Cp), cg_Wt O cA upA q lam mu →
    ∀ (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (dA + 1 + eA)))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (dA + 1 + eA))) (n1 : ℕ) (cc : ℝ),
      galoisOpenActionCocycleData p (dA + 1 + eA) R actA H0 U → isSenOperatorOnSeries p dA eA actA cA upA H0 H1 U T0 n1 cc →
    ∀ (m : ℕ) (ze : Fin (dA + 1 + eA) → ℂ_[p]), (∀ i, ze i ^ (p ^ m) = 1) →
      ∃ D : senModuleData S L Y, (∃ hR : D.R = R,
          ∀ i j, D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j) = torsionCosetPullback O Y q ze (T0 i j)) ∧
        ∃ (C C' : Matrix (Fin D.R) (Fin D.R) S.PS) (N : leafBundle S L Y), leafBundleRealizesSenData D C C' N

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting

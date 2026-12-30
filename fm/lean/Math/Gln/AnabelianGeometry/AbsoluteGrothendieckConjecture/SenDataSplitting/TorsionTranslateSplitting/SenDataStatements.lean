import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenFunctionGaussPoints.U MvPowerSeries

noncomputable section

section Sub

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

def cg_b (O : openImageBaseOver d' e' act' c' up' S) (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))
    (i : Fin h) : padicRationalSpace p S.h :=
  q (Pi.single i 1) ∘ Fin.cast O.hh

def torsionCosetSubst (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
    (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p]) : Fin h → S.PS :=
  fun i => C (O.io (ze i)) * (Y.ua (cg_b O q i) - 1)

def torsionCosetPullback (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
    (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : S.PS :=
  MvPowerSeries.subst (torsionCosetSubst O Y q ze) (MvPowerSeries.map O.io (taylorSeriesAtPoint (fun i => ze i - 1) f))

def cg_Wt {dA eA : ℕ} (O : openImageBaseOver d' e' act' c' up' S)
    (cA : Fin (dA + 1) → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])) (upA : Fin eA → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p]))
    (q : padicRationalSpace p (dA + 1 + eA) →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (lam : Fin (dA + 1) → Cp)
    (mu : Fin eA → Fin S.e → Cp) : Prop :=
  (∀ i, S.be (cg_b O q i) = ∑ j, O.io (cA j (Pi.single i 1)) * lam j) ∧
    ∀ i l, S.up l (cg_b O q i) = ∑ k, O.io (upA k (Pi.single i 1)) * mu k l

end Sub

variable (p : ℕ) [Fact p.Prime]

def hodgeTateQuotientExists : Prop := ∀ (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up → ∀ (d0 : ℕ) (ι : Fin (d0 + 1) ↪ Fin (d + 1)),
    (∀ la : Fin (d + 1) → ℂ_[p], (∀ a, (∀ j, c (ι j) a = 0) → ∑ l, la l * c l a = 0) →
      ∀ l, l ∉ Set.range ι → la l = 0) →
    ∃ (e0 : ℕ) (actB : OpenInertiaAction p (d0 + 1 + e0)) (cb : Fin (d0 + 1) → (padicRationalSpace p (d0 + 1 + e0) →+ ℂ_[p]))
      (upB : Fin e0 → (padicRationalSpace p (d0 + 1 + e0) →+ ℂ_[p]))
      (q : padicRationalSpace p (d + 1 + e) →ₗ[ℚ_[p]] padicRationalSpace p (d0 + 1 + e0)),
      openActionHodgeTateData p d0 e0 actB cb upB ∧
      (∀ a : padicRationalSpace p (d + 1 + e), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖q a i‖ ≤ 1) ∧
      (∀ b : padicRationalSpace p (d0 + 1 + e0), (∀ i, ‖b i‖ ≤ 1) → ∃ a, (∀ i, ‖a i‖ ≤ 1) ∧ q a = b) ∧
      (∀ σ a, q (act σ a) = actB σ (q a)) ∧
      (∀ j a, c (ι j) a = cb j (q a)) ∧
      ∀ l, ∃ nu : Fin e → ℂ_[p], ∀ a, upB l (q a) = ∑ k, nu k * up k a

def cosetSenDataViaQuotient : Prop := 3 ≤ p → ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (d' e' : ℕ)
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

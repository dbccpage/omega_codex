import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.SenDataStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

open Classical

section Quot

variable (p : ℕ) [Fact p.Prime]

end Quot

section Sub

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

def torsionCosetPullbackPadicInt (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
    (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : S.PS :=
  torsionCosetPullback O Y q ze (MvPowerSeries.map (rankOneBaseCp p).ι f)

def cg_16u_fixes (act : OpenInertiaAction p (h)) (n : ℕ) (σ : padicInertiaSubgroup p) : Prop :=
  isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧ ∀ i j : Fin h, (p : ℤ_[p]) ^ n ∣ openActionMatrixEntry p act σ i j - if i = j then 1 else 0

def cg_16u_SenCoset (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
    (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))
    (act : OpenInertiaAction p (h)) (ze : Fin h → ℂ_[p]) (n : ℕ)
    (H1 : Subgroup (padicInertiaSubgroup p)) {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (D : senModuleData S L Y) : Prop :=
  ∃ hR : D.R = R,
    (D.H : Set G) = {σ | O.res σ ∈ H1 ∧ cg_16u_fixes act n (O.res σ)} ∧
    (∀ σ ∈ D.H, ∀ i j,
      D.U σ (Fin.cast hR.symm i) (Fin.cast hR.symm j) = torsionCosetPullbackPadicInt O Y q ze (U (O.res σ) i j)) ∧
    ∀ i j, D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j) = torsionCosetPullback O Y q ze (T0 i j)

end Sub

section Second

variable {p : ℕ} [Fact p.Prime] {d f e e'' : ℕ}

end Second

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting

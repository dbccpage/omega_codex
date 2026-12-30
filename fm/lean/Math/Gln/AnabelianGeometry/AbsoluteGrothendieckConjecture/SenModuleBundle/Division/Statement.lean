import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.Div

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def divisibilityViaTaylor {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Prop :=
  W4Norm S → taylorDetectsDivisibility S L →
  ∀ f : S.PS, (∀ r ∈ admissibleNormRadii Cp p, f ∈ tateAlgebraEqualRadius Cp S.g r) →
    (∃ n1, L.n0 ≤ n1 ∧ ∀ n, n1 ≤ n → ∀ χ : AddChar (padicRationalSpace p S.h) Cp, (∀ t ∈ S.T, χ t = 1) →
      X 0 ∣ taylorExpansionAtChar S χ (Y.jt n f)) →
    ∃ q : S.PS, (∀ r ∈ admissibleNormRadii Cp p, q ∈ tateAlgebraEqualRadius Cp S.g r) ∧ f = Y.sF * q

def firstQuotientOfTaylor {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
    (D : senModuleData S L Y) : Prop :=
  taylorExpansionRingHom S L Y → taylorDetectsDivisibility S L → quotientsOfLocalNormalForm S → firstQuotientExists D

def secondQuotientOfTaylor {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
    (D : senModuleData S L Y) : Prop :=
  taylorExpansionRingHom S L Y → taylorDetectsDivisibility S L → quotientsOfLocalNormalForm S → secondQuotientExists D

end

end AbsoluteGrothendieck.SenModuleBundle.Div

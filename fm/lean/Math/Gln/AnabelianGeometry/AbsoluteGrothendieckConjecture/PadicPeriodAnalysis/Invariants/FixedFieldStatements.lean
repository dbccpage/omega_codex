import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def axSenTateForBase (S : W4Base p Cp G) : Prop :=
  ∀ x : Cp, (∀ σ ∈ S.De, σ • x = x) → x ∈ S.F'

def fixedFieldClosedFinite (S : W4Base p Cp G) : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) →
    IsClosed (S.fix H : Set Cp) ∧ S.F' ≤ S.fix H ∧ (∀ x ∈ S.fix H, IsAlgebraic S.F' x) ∧
      S.finOverF' (S.fix H)

def tateTraceFunctionalProps (S : W4Base p Cp G) (F : Subfield Cp) (H : Subgroup G) {k : ℕ}
    (th : Fin k → Cp) (A : ℝ) (l : Fin k → Cp → Cp) : Prop :=
  ∀ j, (∀ x ∈ F, l j x ∈ S.C) ∧
    (∀ x ∈ F, ∀ z ∈ F, l j (x + z) = l j x + l j z) ∧
    (∀ c ∈ S.C, ∀ x ∈ F, l j (c * x) = c * l j x) ∧
    (∀ x ∈ F, ‖l j x‖ ≤ A * ‖x‖) ∧
    (∀ i, l j (th i) = if i = j then 1 else 0) ∧
    (∀ σ ∈ H, ∀ x ∈ F, l j (σ • x) = σ • l j x)

def traceFunctionalsExtendToFixed (S : W4Base p Cp G) : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ (k : ℕ) (th : Fin k → Cp) (A : ℝ)
    (l : Fin k → Cp → Cp), (∀ i, th i ∈ S.F') → tateTraceFunctionalProps S S.F' H th A l →
    ∃ A'' : ℝ, ∃ l'' : Fin k → Cp → Cp, tateTraceFunctionalProps S (S.fix H) H th A'' l''

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

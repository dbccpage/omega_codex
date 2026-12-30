import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def taylorIndepOfRepresentative (S : W4Base p Cp G) : Prop :=
  ∀ χ : AddChar (padicRationalSpace p S.h) Cp, (∀ t ∈ S.T, χ t = 1) →
    ∀ y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h),
      taylorExpansionAtChar S χ (Ideal.Quotient.mk (Ideal.span S.rel) y) = taylorExpansionOfRep S χ y

def CharactersSeparateLatticeModT (S : W4Base p Cp G) (L : LeafData S) : Prop :=
  ∀ n, L.n0 ≤ n → ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, a - b ∉ S.T →
    ∃ χ : AddChar (padicRationalSpace p S.h) Cp, (∀ t ∈ S.T, χ t = 1) ∧ χ a ≠ χ b

def charactersLinearIndependence (S : W4Base p Cp G) (L : LeafData S) : Prop :=
  ∀ n, L.n0 ≤ n → ∀ s : Finset (padicRationalSpace p S.h), (∀ a ∈ s, a ∈ S.lat n) →
    (∀ a ∈ s, ∀ b ∈ s, a - b ∈ S.T → a = b) → ∀ c : padicRationalSpace p S.h → Cp,
    (∀ χ : AddChar (padicRationalSpace p S.h) Cp, (∀ t ∈ S.T, χ t = 1) → ∑ a ∈ s, c a * χ a = 0) →
      ∀ a ∈ s, c a = 0

def divisionByFirstVariable (S : W4Base p Cp G) : Prop :=
  ∀ f ∈ S.PolydiscTateAlgebra ⊤, (X 0 : S.PS) ∣ f → ∃ q ∈ S.PolydiscTateAlgebra ⊤, f = X 0 * q

end

end AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion

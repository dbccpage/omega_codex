import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

def baseEquivariantFunctionals {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) : Prop :=
  ∃ A : ℝ, ∃ l : Fin (S.d + 1) → Cp → Cp, ∀ j,
    (∀ x ∈ S.F', l j x ∈ S.C) ∧
    (∀ x ∈ S.F', ∀ z ∈ S.F', l j (x + z) = l j x + l j z) ∧
    (∀ c ∈ S.C, ∀ x ∈ S.F', l j (c * x) = c * l j x) ∧
    (∀ x ∈ S.F', ‖l j x‖ ≤ A * ‖x‖) ∧
    (∀ i, l j (S.ta i) = if i = j then 1 else 0) ∧
    (∀ (σ : G), ∀ x ∈ S.F', l j (σ • x) = σ • l j x)

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

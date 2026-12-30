import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFieldStatements

namespace AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial

section
variable (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (M' : Type) [Field M'] [Algebra (RatFunc Ω) M']
  [FiniteDimensional (RatFunc Ω) M'] [Algebra Ω M'] [IsScalarTower Ω (RatFunc Ω) M']

def IrreducibleRelationAtPole : Prop := ∀ (P : Place Ω M') (h ψ : M'), P.1.valuation h < 1 → h ≠ 0 → ψ ∉ P.1 →
  ∃ G : Polynomial (Polynomial Ω), Irreducible G ∧ G.eval₂ (Polynomial.aeval h).toRingHom ψ = 0 ∧
    G.leadingCoeff.eval 0 = 0 ∧ ∃ i, (G.coeff i).eval 0 ≠ 0

def PlaceOverPointOfRelation : Prop := ∀ (h ψ : M') (G : Polynomial (Polynomial Ω)), Transcendental Ω h → Irreducible G →
  G.eval₂ (Polynomial.aeval h).toRingHom ψ = 0 → ∀ η r : Ω, G.eval₂ (Polynomial.evalRingHom η) r = 0 →
    ∃ P : Place Ω M', P.1.valuation (h - algebraMap Ω M' η) < 1 ∧ P.1.valuation (ψ - algebraMap Ω M' r) < 1
end

end AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas

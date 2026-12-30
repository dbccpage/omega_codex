import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def InVol (m : SymplecticMeasureData F S0 n) : Prop := m.μ m.D < ⊤
def InSpecL' (l : LeviMeasureData F S0 n) : Prop := l.m.μ l.m.D < ⊤ ∧
  ∀ A ∈ C2 ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (𝒩L F S0 _) l.m.μ l.m.D,
    (∀ ρ, l.Cusp ρ → ∀ φ ∈ ρ, ∫ g in l.m.D, A g * starRingEnd ℂ (φ g) ∂l.m.μ = 0) → A = 0
end WhittakerFunctionals

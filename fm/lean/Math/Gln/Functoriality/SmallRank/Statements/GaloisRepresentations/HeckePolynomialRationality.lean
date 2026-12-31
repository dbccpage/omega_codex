import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual
open NumberField Polynomial
noncomputable section
namespace UnitaryTraceFormula
def Rational : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (f : RamanujanSelberg.Form K), RegAlg f → ConjSelfDual f →
  ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ (v : RamanujanSelberg.Pl K) (a : Multiset ℂ), RamanujanSelberg.Sat v f.φ a → ∀ j,
    ((a.map fun α => X - C ((√(RamanujanSelberg.q v) : ℂ) ^ (f.n - 1) * α)).prod).coeff j ∈ M
end UnitaryTraceFormula

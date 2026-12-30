import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
namespace UnitaryConverseTheorem
theorem tComp (h : UnitaryWhittaker.EndGlob) : UnitaryLift.LocalComponentsDetermined := fun E _ _ _ n ψ m σ 𝒲 𝒲' hn hE hc hg h1 h2 => by
  have F : UnitaryWhittaker.UnitaryFlathTheorem ψ m := ((h E n ψ hE hn).2 m).2.2.2.2.1
  obtain ⟨-, G⟩ := F σ hc hg
  have := G 𝒲' h2
  exact this.2.2.2 𝒲 h1
end UnitaryConverseTheorem

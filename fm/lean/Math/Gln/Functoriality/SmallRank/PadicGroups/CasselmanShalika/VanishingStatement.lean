import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.HeckeRelationStatements
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals
def StVan : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (OddUnitaryAtPlace n v) V) (ψ : AddChar (Fv F v) Circle)
  (Λ : V →ₗ[ℂ] ℂ), IsOddUnramifiedInvolution v → Unram v ψ → (∀ u ∈ OddUnitaryBorelRadical n (Fv F v), ∀ z, Λ (π u z) = chU ψ u * Λ z) →
  (∀ u ∈ OddUnitaryBorelRadical n (Fv F v), u ∈ UnitaryIwahori n v → ∀ z, Λ (π u z) = Λ z) ∧
  ∀ μ : Fin n → ℤ, ¬ (Antitone μ ∧ 0 ≤ lastZ μ) → ∀ y ∈ fx π (UnitaryIwahori n v), Λ (π (tU μ) y) = 0
end UnitaryLift.UnitaryCasselmanShalika₂

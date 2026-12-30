import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndPolytope.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}

def activeSteps (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) : SpecialFibreComponents E → Fin N → Prop := fun ψ i => ψ = X.j (st i).1

theorem diagEndPol (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (z z' : (X.sf n st).Tp X.S)
    (w w' : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (hd : (X.sf n st).IsDiagonalChain w z) (hd' : (X.sf n st).IsDiagonalChain w' z')
    (hf : ∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ)
    (hreg : ∀ ψ : SpecialFibreComponents E, StrictAnti fun l : Fin n => ∑ τ ∈ Finset.univ.filter (fun τ => X.j τ = ψ), lamOfK n st τ l)
    (hu : X.IsUnbrokenTuple st z) (hu' : X.IsUnbrokenTuple st z') :
    ∃ m : ℕ, 0 < m ∧ Relation.ReflTransGen
      (PhiModuleTheory.P.Step p frobeniusInvComponent ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) fun _ _ => 1))
      ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w) ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w') :=
  ArtinAllFieldsProofs.DiagonalChainTightSets.main X st z z' w w' hd hd' hf hreg hu hu'
end ArtinAllFieldsProofs.PotentialDiagonalisability

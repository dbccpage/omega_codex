import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ResiduallyTrivialLift.IntegralLift
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem carry (𝒦' : PField p) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (hR : Realises 𝒦' k P j)
    (ρ : PadicHodge.LRep p n) (hρ : ResOn 𝒦'.fixingSubgroup ρ) :
    ∃ σ : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p), Carries j 𝒦'.fixingSubgroup ρ σ ∧ ∀ g ∈ AutomorphyLiftingStatement.loc k P, AutomorphyLiftingStatement.red σ g = 1 := by
  classical
  choose v hv using ArtinAllFieldsProofs.RestrictionLift.lift_on 𝒦'.fixingSubgroup ρ hρ
  refine ⟨fun g => v (Function.invFun (DworkFamily.St.res j) g), fun s hs => ?_, fun g _ => (hv _).1⟩
  show Matrix.GeneralLinearGroup.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p))
    (v (Function.invFun (DworkFamily.St.res j) (DworkFamily.St.res j s))) = ρ s
  rw [Function.leftInverse_invFun (ArtinAllFieldsProofs.RestrictionLift.res_inj j) s]
  exact (hv s).2 hs

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection

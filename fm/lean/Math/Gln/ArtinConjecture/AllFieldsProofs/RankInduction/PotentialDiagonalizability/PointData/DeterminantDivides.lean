import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.CrystallinePoints.CrystallineDatum
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeterminantDivisibility.Descent
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_det_mul_eq_prod_pow (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (hS : HasBreuilKisinEntries B 𝒜)
    (hx : Exact (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ _)))
    (ℬ : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (hh : ℕ)
    (hB : 𝒜 * ℬ = ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ hh)) • (1 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))) :
    ∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x ∧ 𝒜.det * c = (∏ τ, X.ξ τ) ^ M :=
  ArtinAllFieldsProofs.DeterminantDivisibilityDescent.exists_det_mul_eq_prod_xi_pow B ϖ hE X hX 𝒜 hS ℬ hh hB
end ArtinAllFieldsProofs.PotentialDiagonalisability

import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ResiduallyTrivialSubgroup.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem l6Open (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {lam : Sg E → Fin n → ℕ}
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat lam o)
    (hsm : ∀ i j, Smooth (fun g => gD A g) (δ.γ.val i j))
    (hA0 : ∀ g ∈ B.𝒦.fixingSubgroup, δ.A0.val.map (mσ A g).B = δ.A0.val)
    (hM : ∀ g ∈ B.M.fixingSubgroup, δ.γ.val.map (gD A g) = δ.γ.val ∧ ∃ r : GL (Fin n) A,
      (∀ i j, o ϖ ∣ (r.val - 1) i j) ∧ r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P) :
    ∃ H' : Subgroup (Γ p), IsFiniteSubextensionGroup B.M H' ∧ H' ≤ B.𝒦.fixingSubgroup ∧ ∀ g ∈ H', δ.γ.val.map (gD A g) = δ.γ.val ∧
      ∃ r : GL (Fin n) A, (∀ i j, o ϖ ∣ (r.val - 1) i j) ∧ r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P :=
  ArtinAllFieldsProofs.CongruenceSubgroupOpen.main B ϖ (ArtinAllFieldsProofs.CongruenceSubgroupOpen.dvd_of_unif hE.unif) hA δ hsm hM
end ArtinAllFieldsProofs.PotentialDiagonalisability

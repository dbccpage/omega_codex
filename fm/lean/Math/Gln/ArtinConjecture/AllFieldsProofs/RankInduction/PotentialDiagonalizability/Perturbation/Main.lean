import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Perturbation.NearbyPeriodMatrix
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Perturbation.Integrality
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Perturbation.GaloisRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Perturbation.OpenSubgroup
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lemma6Coef (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (lam : SgK B.𝒦 E → Fin n → ℕ) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A)
    {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat (liftLam lam) o) :
    ∃ κ m : ℕ, ∀ (H : Subgroup (Γ p)), Rational B.𝒦 B.M ϖ δ H → ∀ γ' : GL (Fin n) (BdRPlusWithCoefficients p A), (∀ i j, Smooth (fun g => gD A g) (γ'.val i j)) →
      (∀ g ∈ H, γ'.val.map (gD A g) = γ'.val) → (∀ i j, IsSmallInDeRham p A κ m ((γ'.val - δ.γ.val) i j)) →
      ∃ (δ' : Dat (liftLam lam) o) (ρ : Γ p → GL (Fin n) A) (H' : Subgroup (Γ p)), δ'.A0 = δ.A0 ∧ δ'.γ = γ' ∧
        IsFiniteSubextensionGroup B.M H' ∧ GalOnK B.𝒦 ϖ δ' H' ρ := by
  obtain ⟨h, hN⟩ := l6Near hA δ
  obtain ⟨s, hI⟩ := exists_congruent_one_mul_map_eq B ϖ hE lam hA δ h
  obtain ⟨κ, m, hN'⟩ := hN s
  refine ⟨κ, m, fun H hR γ' hsm hfix hnear => ?_⟩
  obtain ⟨δ', X, e1, e2, hX, hP⟩ := hN' γ'.val hnear
  have e2' : δ'.γ = γ' := Units.ext e2
  have hfix' : ∀ g ∈ H, δ'.γ.val.map (gD A g) = δ'.γ.val := fun g hg => by rw [e2']; exact hfix g hg
  have hsm' : ∀ i j, Smooth (fun g => gD A g) (δ'.γ.val i j) := fun i j => by rw [e2']; exact hsm i j
  have hrH := hI H hR δ' X e1 hX hP hfix'
  obtain ⟨H', hO, hle, hH'⟩ := l6Open B ϖ hE hA δ' hsm' (fun g hg => by rw [e1]; exact hR.fixA0 g hg)
    (fun g hg => ⟨hfix' g (hR.geM hg), hrH g (hR.geM hg)⟩)
  obtain ⟨ρ, hρ⟩ := exists_galois_representation_on ϖ hA δ' H' hO.1 hle hsm' (fun g hg => (hH' g hg).1) (fun g hg => (hH' g hg).2)
  exact ⟨δ', ρ, H', e1, e2', hO, hρ⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability

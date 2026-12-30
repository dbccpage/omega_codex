import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrunwaldWang.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.FirstOrderClasses
open ArtinSoluble

theorem grunwaldWang {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {U : Subgroup GQ} (hU : IsOpen (U : Set GQ))
    (P : Set QPlace) (hPf : (QPlace.char '' P).Finite) (hPs : ∀ u ∈ U, ∀ v ∈ P, u • v ∈ P)
    (ψ : QPlace → GQ → ZMod p)
    (hmul : ∀ v ∈ P, ∀ x ∈ v.D ⊓ U, ∀ y ∈ v.D ⊓ U, ψ v (x * y) = ψ v x + ψ v y)
    (hcont : ∀ v ∈ P, ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ ∀ x ∈ v.D ⊓ U, ∀ y ∈ v.D ⊓ N, ψ v (x * y) = ψ v x)
    (hconj : ∀ v ∈ P, ∀ u ∈ U, ∀ x ∈ v.D ⊓ U, ψ (u • v) (u * x * u⁻¹) = ψ v x) :
    ∃ χ : GQ → ZMod p, (∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ N ≤ U ∧ ∀ x ∈ U, ∀ y ∈ N, χ (x * y) = χ x) ∧
      (∀ x ∈ U, ∀ y ∈ U, χ (x * y) = χ x + χ y) ∧ ∀ v ∈ P, ∀ x ∈ v.D ⊓ U, χ x = ψ v x :=
  ArtinAllFieldsProofs.GrunwaldWangOddPrime.grunwald_wang_zmod_prime hp hU P hPf hPs ψ hmul hcont hconj

theorem exists_ramified_local_char {p : ℕ} [Fact p.Prime] (v : QPlace) (hv : v.char ≠ p)
    (hmu : ∀ x ∈ v.D, (p : ℤ_[p]) ∣ ((eps p (ofAbsGaloisRat p x) : ℤ_[p]ˣ) : ℤ_[p]) - 1) :
    ∃ ψ : GQ → ZMod p, (∀ x ∈ v.D, ∀ y ∈ v.D, ψ (x * y) = ψ x + ψ y) ∧
      (∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ ∀ x ∈ v.D, ∀ y ∈ v.D ⊓ N, ψ (x * y) = ψ x) ∧
      ∃ τ ∈ v.I, ψ τ = 1 :=
  ArtinAllFieldsProofs.GrunwaldWangOddPrime.ramified v hv hmu

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.FirstOrderClasses

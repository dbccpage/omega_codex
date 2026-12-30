import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.BoundedAdditiveMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.Tower

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

theorem cocycle_mem_towerLimit_and_symm {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
    [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ) (b : isometricAutFixing S.FF → CC)
    (hcoc : ∀ σ τ, b (σ * τ) = σ.1 (b τ) + b σ) (hoo : ∀ σ ∈ kummerKernel S κ, b σ = 0) :
    (∀ σ, b σ ∈ rootsAdjoinClosure S r) ∧ ∀ σ τ, τ.1 (b σ) - b σ = σ.1 (b τ) - b τ := by
  have hconj : ∀ σ η, η ∈ kummerKernel S κ → σ⁻¹ * η * σ ∈ kummerKernel S κ := by
    intro σ η hη i
    rw [kummerMap_mul_eq_add S h, kummerMap_mul_eq_add S h, kummerCharacter_apply_inv S h, hη i]
    ring
  have hfix : ∀ σ, ∀ η ∈ kummerKernel S κ, η.1 (b σ) = b σ := by
    intro σ η hη
    have e1 : b (η * σ) = η.1 (b σ) + b η := hcoc η σ
    rw [hoo η hη, add_zero] at e1
    have e2 : η * σ = σ * (σ⁻¹ * η * σ) := by group
    have e3 : b (σ * (σ⁻¹ * η * σ)) = σ.1 (b (σ⁻¹ * η * σ)) + b σ := hcoc _ _
    rw [hoo _ (hconj σ η hη), map_zero, zero_add] at e3
    rw [← e1, e2, e3]
  refine ⟨fun σ => ?_, fun σ τ => ?_⟩
  · obtain ⟨x'', hx'', hle⟩ := axLemmaTowerLimit_of_isKummerData S ε r κ h (b σ) 0
      (fun η hη => by rw [hfix σ η hη, sub_self, norm_zero])
    rw [mul_zero] at hle
    have : b σ = x'' := sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    rw [this]; exact hx''
  · have hc : (σ * τ)⁻¹ * (τ * σ) ∈ kummerKernel S κ := by
      intro i
      rw [kummerMap_mul_eq_add S h, kummerCharacter_apply_inv S h, kummerMap_mul_eq_add S h, kummerMap_mul_eq_add S h]
      ring
    have e1 : τ * σ = (σ * τ) * ((σ * τ)⁻¹ * (τ * σ)) := by group
    have e2 : b (τ * σ) = b (σ * τ) := by
      rw [e1, hcoc (σ * τ), hoo _ hc, map_zero, zero_add]
    rw [hcoc τ σ, hcoc σ τ] at e2
    linear_combination e2

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
